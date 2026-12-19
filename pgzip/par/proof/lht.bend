# The hit at flag True, its start (PAR-PLAN.md 10, step 6 (c)): the
# chain's invariant at the hit as gs4's RM records at a block head. A
# chain whose place says at && go (ladvn's pat, pgo) and whose reader has
# gs4's RI stands at AMem{seen} (amem), its status RGo, and RM's snapshot
# there is a block head that is not the last (Ws.SH{.., False}) of a live
# slice (Ws.KL): RMK gives RM's records with that snapshot, as lws's FRN /
# FRC and lrun4's FRR take them (RMH).
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/hblock.bend as Hb
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../crc32/crc32.bend as Crc32
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/topa.bend as Ta
import ../../../proof-kit/array.bend as Arr
import ../../seg.bend as SG
import ../seg.bend as Ls
import ../mark.bend as Ml
import ../chain.bend as C
import ../../chk.bend as CK
import ./lfin.bend as Lf
import ./lplace.bend as Lp
import ./lround.bend as Lr
import ./lstepn.bend as Ln
import ./lmstep.bend as Lms
import ./lkey.bend as Lky
import ./lkey2.bend as Lk2
import ./lvf.bend as Lvf
import ./lchk.bend as Lck
import ./lhq.bend as Lhq
import ./lhf.bend as Lhf
import ./lswp2.bend as Lsw2
import ./lons.bend as On
import ./ladvn.bend as Ladvn
import ./lful3.bend as Lf3
import ./ltab.bend as Tb
import ./lcut.bend as Lc
import ../../../deflate/proof/wout.bend as Wo

# The snapshot at a head
# ----------------------

# a snapshot that is a block head, not the last, of a live slice
type SHD<-s: Ws.Sp, -k: Ws.Sk> is Data:
  SHD{r: Hb.RS, o: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, es: {s == Ws.SH{r, o, fs, ps, False{}} : Ws.Sp}, ek: {k == Ws.KL{} : Ws.Sk}}

def SHS(s: Ws.Sp, +hat: {Bool.and(Lf.hdf(Ws.sph(s)), Bool.not(Ws.slast(s))) == True{} : Bool}) -> SHD<s, Ws.KL{}>:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      match last:
        case True{}:
          Nt.clash.ft(SHD<Ws.SH{r, o, fs, ps, True{}}, Ws.KL{}>, hat)
        case False{}:
          SHD{r, o, fs, ps, {==}, {==}}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      Nt.clash.ft(SHD<Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, hat)
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      Nt.clash.ft(SHD<Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}>, hat)
    case Ws.SE{+r, +o, +ps}:
      Nt.clash.ft(SHD<Ws.SE{r, o, ps}, Ws.KL{}>, hat)

# Exported: place's at at a snapshot of slice k (its phase wrap(k, sph(s))
# a head, s not last) and a live status ks(k): k is KL, s is SH{.., False}
def SHK(s: Ws.Sp, k: Ws.Sk, +hgo: {Lr.isgo(R4.ks(k)) == True{} : Bool}, +hat: {Bool.and(Lf.hdf(Ws.wrap(k, Ws.sph(s))), Bool.not(Ws.slast(s))) == True{} : Bool}) -> SHD<s, k>:
  match k:
    case Ws.KL{}:
      SHS(s, hat)
    case Ws.KF{}:
      Nt.clash.ft(SHD<s, Ws.KF{}>, hgo)
    case Ws.KI{}:
      Nt.clash.ft(SHD<s, Ws.KI{}>, hgo)

# RM's records at a head
# ----------------------

# Exported: RM's records with the snapshot a head SH{r, oN, fs, ps, False}
# of a live slice, at AMem{seen}, status RGo
type RMH<-K: R4.Km, -zz: W.Wz, -crc: U32, -cnt: U32, -from: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, -d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -e: Nat, -lim: U32, -Q: Nat, -G: List<&2, U32>, -out: List<&2, U32>, -m: Nat> is Data:
  RMH{seen: U32, os: List<&2, U32>, pos: U32, r: Hb.RS, oN: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, done: List<&2, U32>, D: List<&2, U32>, o: List<&2, U32>, tl: List<&2, U32>, o2: List<&2, U32>, pad: List<&2, Bool>, B: Nat,
    eat: {at == Rr.AMem{seen} : Rr.At},
    est: {st == Rr.RGo{} : Rr.Rs},
    ezz: {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}) : W.Wz},
    efp: {from == pos : U32},
    ow: R4.OW(os, pos, G, lim, Q),
    hI: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool},
    hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool},
    hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool},
    hIB: {Nat.is_lt(B, I) == False{} : Bool},
    htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>},
    hob: {Sp.is_bytes(o) == True{} : Bool},
    hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    hc: {crc == Crc32.list(0, D) : U32},
    hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32},
    hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>},
    gz: R4.NX(K, o, tl, o2),
    hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}}

# place's at of a snapshot
def wat(zz: W.Wz) -> Bool:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      Bool.and(Lf.hdf(ph), Bool.not(last))

# RM's records with the head put in
def RMS2(+K: R4.Km, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat,
    +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +k: Ws.Sk,
    +ezz: {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k) : W.Wz}, +eks: {R4.ks(k) == st : Rr.Rs}, +efp: {from == pos : U32}, +ow: R4.OW(os, pos, G, lim, Q),
    +hI: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hc: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2),
    +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat},
    +sh: SHD<s, k>) -> RMH<K, zz, crc, cnt, from, Rr.AMem{seen}, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>:
  match sh:
    case SHD{+r, +oN, +fs, +ps, +es, +ek}:
      RMH{seen, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, {==},
        Equal.trans(Rr.Rs, st, R4.ks(k), Rr.RGo{}, Equal.sym(Rr.Rs, R4.ks(k), st, eks), Equal.cong(Ws.Sk, Rr.Rs, x => R4.ks(x), k, Ws.KL{}, ek)),
        (%ek : {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, oN, fs, ps, False{}}, _) : W.Wz}; (%es : {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, _, k) : W.Wz}; ezz)),
        efp, ow,
        (%es : Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, _); hI),
        hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hm}


# RM's records, the head found (SHK) and put in
def RMS(+K: R4.Km, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat,
    +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +k: Ws.Sk,
    +ezz: {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k) : W.Wz}, +eks: {R4.ks(k) == st : Rr.Rs}, +efp: {from == pos : U32}, +ow: R4.OW(os, pos, G, lim, Q),
    +hI: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hc: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2),
    +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat},
    +hgo: {Lr.isgo(st) == True{} : Bool}, +hat: {wat(zz) == True{} : Bool}) -> RMH<K, zz, crc, cnt, from, Rr.AMem{seen}, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>:
  +hgk = Equal.trans(Bool, Lr.isgo(R4.ks(k)), Lr.isgo(st), True{}, Equal.cong(Rr.Rs, Bool, x => Lr.isgo(x), R4.ks(k), st, eks), hgo)
  +hak = Equal.trans(Bool, wat(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k)), wat(zz), True{}, Equal.cong(W.Wz, Bool, x => wat(x), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k), zz, Equal.sym(W.Wz, zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k), ezz)), hat)
  RMS2(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m, os, pos, s, done, D, o, tl, o2, pad, B, k, ezz, eks, efp, ow, hI, hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hm, SHK(s, k, hgk, hak))

# RM unpacked
def RMU(+K: R4.Km, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat,
    +rm: R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m), +hgo: {Lr.isgo(st) == True{} : Bool}, +hat: {wat(zz) == True{} : Bool}) -> RMH<K, zz, crc, cnt, from, Rr.AMem{seen}, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>:
  match rm:
    case (+os, +r1):
      match r1:
        case (+pos, +r2):
          match r2:
            case (+s, +r3):
              match r3:
                case (+done, +r4):
                  match r4:
                    case (+D, +r5):
                      match r5:
                        case (+o, +r6):
                          match r6:
                            case (+tl, +r7):
                              match r7:
                                case (+o2, +r8):
                                  match r8:
                                    case (+pad, +r9):
                                      match r9:
                                        case (+B, +r10):
                                          match r10:
                                            case (+k, +r11):
                                              match r11:
                                                case (+ezz, +r12):
                                                  match r12:
                                                    case (+eks, +r13):
                                                      match r13:
                                                        case (+efp, +r14):
                                                          match r14:
                                                            case (+ow, +r15):
                                                              match r15:
                                                                case (+hI, +r16):
                                                                  match r16:
                                                                    case (+hpd, +r17):
                                                                      match r17:
                                                                        case (+hT, +r18):
                                                                          match r18:
                                                                            case (+hBz, +r19):
                                                                              match r19:
                                                                                case (+hIB, +r20):
                                                                                  match r20:
                                                                                    case (+htl, +r21):
                                                                                      match r21:
                                                                                        case (+hob, +r22):
                                                                                          match r22:
                                                                                            case (+hD, +r23):
                                                                                              match r23:
                                                                                                case (+hc, +r24):
                                                                                                  match r24:
                                                                                                    case (+hcn, +r25):
                                                                                                      match r25:
                                                                                                        case (+hout, +r26):
                                                                                                          match r26:
                                                                                                            case (+gz, +hm):
                                                                                                              RMS(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m, os, pos, s, done, D, o, tl, o2, pad, B, k, ezz, eks, efp, ow, hI, hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hm, hgo, hat)

# Exported: a reader with gs4's RI whose place is at && go (amem(at) and the
# phase a head, not last; status RGo) stands at AMem{seen} at a head: RMH
def RMK(+K: R4.Km, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eofr: Bool, st: Rr.Rs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat,
    +hri: R4.RI(K, Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m),
    +hgo: {Lr.isgo(st) == True{} : Bool}, +hat: {Bool.and(Lp.hdm(Lp.amem(at), ph), Bool.not(last)) == True{} : Bool}) -> RMH<K, W.Wz{br, o, pos, ph, last}, crc, cnt, from, at, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>:
  match at:
    case Rr.AMem{+seen}:
      match hri:
        case (+he, +h1):
          match h1:
            case (+hs, +ra):
              RMU(K, W.Wz{br, o, pos, ph, last}, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m, ra, hgo, hat)
    case Rr.ATrl{}:
      Nt.clash.ft(RMH<K, W.Wz{br, o, pos, ph, last}, crc, cnt, from, Rr.ATrl{}, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>, hat)
    case Rr.AHdr{}:
      Nt.clash.ft(RMH<K, W.Wz{br, o, pos, ph, last}, crc, cnt, from, Rr.AHdr{}, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>, hat)
    case Rr.AFirst{}:
      Nt.clash.ft(RMH<K, W.Wz{br, o, pos, ph, last}, crc, cnt, from, Rr.AFirst{}, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>, hat)
    case Rr.AScan{+flg, +hp}:
      Nt.clash.ft(RMH<K, W.Wz{br, o, pos, ph, last}, crc, cnt, from, Rr.AScan{flg, hp}, eof, st, d, z, I, N, n, e, lim, Q, G, out, m>, hat)

# The key at the hit
# ------------------

def skey(s: C.Sx) -> U32:
  match s:
    case C.SNone{vw}:
      0
    case C.SOn{+st}:
      0
    case C.SGot{vw, x, +key}:
      key

def sgot(s: C.Sx) -> Bool:
  match s:
    case C.SNone{vw}:
      False{}
    case C.SOn{+st}:
      False{}
    case C.SGot{vw, x, +key}:
      True{}

def SXI(b: Bool, -v: C.Vw, -x: C.Xs, +key0: U32, -vw: C.Vw, -x2: C.Xs, +key: U32, +h: {C.sx_if(b, v, x, key0) == C.SGot{vw, x2, key} : C.Sx}) -> {key == key0 : U32}:
  match b:
    case True{}:
      Equal.sym(U32, key0, key, Equal.cong(C.Sx, U32, s => skey(s), C.SGot{v, x, key0}, C.SGot{vw, x2, key}, h))
    case False{}:
      Nt.clash.ft({key == key0 : U32}, Equal.cong(C.Sx, Bool, s => sgot(s), C.SNone{v}, C.SGot{vw, x2, key}, h))

def SXF(r: List<&1, C.Ck> & Bool, -br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, -t: Array<U32>, -ms: List<&2, C.Mk>, -v: C.Vw, +key0: U32, +lim: U32, -vw: C.Vw, -x2: C.Xs, +key: U32,
    +h: {C.sx_fit(r, br, o, pos, ph, last, t, ms, v, key0, lim) == C.SGot{vw, x2, key} : C.Sx}) -> {key == key0 : U32}:
  match r:
    case (cs, +ok):
      SXI(Bool.and(U32.is_le(pos, lim), ok), v, C.Xs{W.Wz{br, o, pos, ph, last}, t, cs, ms}, key0, vw, x2, key, h)

def SXO(r: Array<U32> & C.Xs, +n: U32, +inb: U32, -eof: Bool, +stop: U32, +key0: U32, +lim: U32, -vw: C.Vw, -x2: C.Xs, +key: U32,
    +h: {C.sx_of(r, n, inb, eof, stop, key0, lim) == C.SGot{vw, x2, key} : C.Sx}) -> {key == key0 : U32}:
  match r:
    case (a, C.Xs{W.Wz{br, o, +pos, ph, last}, t, cs, ms}):
      SXF(C.fit_cs(cs, lim), br, o, pos, ph, last, t, ms, C.Vw{a, n, inb, eof, stop}, key0, lim, vw, x2, key, h)

# Exported: a region spec_go found is at the view's key 8 inb + k
def SGK(ok: Bool, a: Array<U32>, +k: U32, +n: U32, +inb: U32, -eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, -vw: C.Vw, -x2: C.Xs, +key: U32,
    +h: {C.spec_go(ok, a, k, n, inb, eof, vs, stop, l, e) == C.SGot{vw, x2, key} : C.Sx}) -> {key == ((inb << 3n) + k : U32) : U32}:
  match ok:
    case True{}:
      SXO(C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(Ls.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e), stop, C.CMAX(), False{}, l, e)),
        n, inb, eof, vs, ((inb << 3n) + k : U32), C.pl_lim(e), vw, x2, key, h)
    case False{}:
      Nt.clash.ft({key == ((inb << 3n) + k : U32) : U32}, Equal.cong(C.Sx, Bool, s => sgot(s), C.SNone{C.Vw{a, n, inb, eof, vs}}, C.SGot{vw, x2, key}, h))

# Exported: and its view's spec_go runs
def SGT(ok: Bool, -a: Array<U32>, +k: U32, +n: U32, +inb: U32, -eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, -vw: C.Vw, -x2: C.Xs, +key: U32,
    +h: {C.spec_go(ok, a, k, n, inb, eof, vs, stop, l, e) == C.SGot{vw, x2, key} : C.Sx}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Equal.cong(C.Sx, Bool, s => sgot(s), C.SNone{C.Vw{a, n, inb, eof, vs}}, C.SGot{vw, x2, key}, h)

# The reader at the key
# ---------------------

# a reader not before its view (not stk) with 8 bp below 2^32: its key
# ck_q = 8 bp - cnt, no borrow
def QCS(+bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hb8: {Nat.is_lt(Rd.e8(U32.to_nat(bp)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hs: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(cnt)) == False{} : Bool}) -> {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat}:
  +Bn = U32.to_nat(bp)
  +Cn = U32.to_nat(cnt)
  +A = U32.to_nat((bp << 3n : U32))
  +e1 = Lky.SHL3(bp, Bn, {==}, e32, h32e, hb8)
  +ed = Equal.trans(Nat, Ta.d8(Bn), Rd.e8(Bn), A, Lms.DE(Bn), Equal.sym(Nat, A, Rd.e8(Bn), e1))
  +hs2 = Equal.trans(Bool, Nat.is_lt(A, Cn), Nat.is_lt(Ta.d8(Bn), Cn), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Cn), A, Ta.d8(Bn), Equal.sym(Nat, Ta.d8(Bn), A, ed)), hs)
  +e2 = Arr.BP.U.sub((bp << 3n : U32), cnt, hs2)
  +e3 = Arr.V.Sub.back(A, Cn, hs2)
  Equal.trans(Nat, Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), Cn), Nat.add(Nat.sub(A, Cn), Cn), Rd.e8(Bn), Equal.cong(Nat, Nat, v => Nat.add(v, Cn), U32.to_nat(CK.ck_q(bp, cnt)), Nat.sub(A, Cn), e2),
    Equal.trans(Nat, Nat.add(Nat.sub(A, Cn), Cn), Nat.add(Cn, Nat.sub(A, Cn)), Rd.e8(Bn), Nt.add.comm(Nat.sub(A, Cn), Cn), Equal.trans(Nat, Nat.add(Cn, Nat.sub(A, Cn)), A, Rd.e8(Bn), e3, e1)))

# Exported: what the hit tells of the reader: no wrap (hX), its key
# ck_q + cnt = 8 bp (hQC), the key's byte in the view (hbn)
type HB3<-r: Hb.RS, -inb: U32, -k2: U32, -N: Nat, -e32: Nat> is Data:
  HB3{hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
      hQC: {Nat.add(U32.to_nat(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))), U32.to_nat(Hb.rcnt(r))) == Rd.e8(U32.to_nat(Hb.rpos(r))) : Nat},
      hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool},
      ek: {k2 == CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32}}

# Exported: HB3 at a hit: the chain's reader r at the view's key 8 inb + k2
# (k2 >> 3 < N: hK2), r inside its view (rinv, P <= N), not stk, the view's
# end below 2^32 bits (hV0)
def HBK(+r: Hb.RS, +inb: U32, +k2: U32, +N: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool},
    +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(r))), U32.to_nat(Hb.rcnt(r))) == False{} : Bool},
    +hK2: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N) == True{} : Bool},
    +hit: {U32.is_eq((((Hb.rpos(r) + inb) << 3n) - Hb.rcnt(r) : U32), ((inb << 3n) + k2 : U32)) == True{} : Bool}) -> HB3<r, inb, k2, N, e32>:
  +Bn = U32.to_nat(Hb.rpos(r))
  +In = U32.to_nat(inb)
  +hX = Lvf.HXB(r, inb, N, e32, hi, hP, hV0)
  +hb8 = Nt.le.lt(Rd.e8(Bn), Rd.e8(Nat.add(Bn, In)), Arr.C4.Nat.up(e32, 1n), Lvf.E8L(Bn, In), hX)
  +hQC = QCS(Hb.rpos(r), Hb.rcnt(r), e32, h32e, hb8, hs)
  +ek = Lk2.KEYH(inb, k2, Hb.rpos(r), Hb.rcnt(r), e32, h32e, hit, hX, hQC)
  HB3{hX, hQC, (%ek : {Nat.is_lt(U32.to_nat(U32.shrn(_, 3n)), N) == True{} : Bool}; hK2), ek}

# The flag
# --------

def RFF(cw: W.Cw, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>)
    -> {Lhf.snd2(C.ready(C.rb_fin(cw, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc))) == Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist())) : Bool}:
  match cw:
    case W.Cw{src, dst}:
      Equal.cong(C.Ch & Bool, Bool, q => Lhf.snd2(q), C.ready(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, dst, C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{src, em, (pos - em : U32)}, oc}}),
        (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, dst, C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{src, em, (pos - em : U32)}, oc}}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist()))),
        Lck.READY(tv, bp, nn, buf, bc, dst, C.hist(), ph, last, crc, cnt, total, C.hist(), at, eofr, st, C.hist(), Con{C.Oc{src, em, (pos - em : U32)}, oc}))

# Exported: the flag True, not cut (HT.n's hr)
def HRN(+tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>,
    +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool},
    +hf: {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}) == True{} : Bool}) -> {Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist())) == True{} : Bool}:
  +e1 = Equal.cong(Bool, Bool, b => Lhf.snd2(C.ready(C.rb_go(b, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, 13n))), Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), False{}, eg)
  +e2 = Equal.cong(C.Ch & Bool, Bool, q => Lhf.snd2(q), C.ready(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}),
    (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist()))),
    Lck.READY(tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc))
  +e3 = Equal.trans(Bool, Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}),
    Lhf.snd2(C.ready(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc})), Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist())), e1, e2)
  Equal.trans(Bool, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist())), Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}), True{},
    Equal.sym(Bool, Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}), Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist())), e3), hf)

# Exported: the flag True, cut (HT.c's hr)
def HRC(+tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>,
    +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool},
    +hf: {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}) == True{} : Bool}) -> {Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist())) == True{} : Bool}:
  +e1 = Equal.cong(Bool, Bool, b => Lhf.snd2(C.ready(C.rb_go(b, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, 13n))), Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), True{}, eg)
  +e3 = Equal.trans(Bool, Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}),
    Lhf.snd2(C.ready(C.rb_go(True{}, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, 13n))), Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist())), e1,
    RFF(C.lw_loop(8192n, W.Cw{o, Array.new(U32, 13n, 0)}, (pos - C.hist() : U32), 0), tv, bp, nn, buf, bc, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc))
  Equal.trans(Bool, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist())), Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}), True{},
    Equal.sym(Bool, Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}), Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist())), e3), hf)

# ch_hit at the flag True
# -----------------------

# Exported: ch_hit at flag True from a chain at a head, AMem{seen}, RGo (as
# RMH gives it; the window packed, CI's): not cut (HTN, lful3's HT.n), the
# region's table T0 over os then lcut's junk; or cut (HTC, HT.c), T0 over
# the last P bytes; either way ch_res of ja_loop from the hit view, the
# chain for lrun4's FIRST; hck: the buffer check
type HTO<-d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -e: Nat, -lim: U32, -P: Nat, -os: List<&2, U32>, -pos: U32, -r: Hb.RS, -seen: U32, -crc: U32, -cnt: U32, -total: U32, -from: U32, -eofr: Bool, -em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, -nv: U32, -inb: U32, -eofv: Bool, -stop: U32, -key: U32, -t: List<&1, C.Sx>, -fuel: Nat> is Data:
  HTN{T0: Arr.D.BT, hT0: {Tb.TW(T0, Lk.lapp(os, Lc.WJ(Pk.packr(e, os), 8192n, (pos - C.hist() : U32), os))) == True{} : Bool}, eq: {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lim, e) : C.Cr},
      eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool}, hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}}
  HTC{T0: Arr.D.BT, hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(P, os), Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(P, os)))) == True{} : Bool}, eq: {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), W.PHead{}, False{}}, crc, cnt, total, C.hist(), Rr.AMem{seen}, eofr, Rr.RGo{}}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, inb, fuel, lim, e) : C.Cr},
      eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}, hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}}

def HTN.mk(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +P: Nat, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +seen: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool}, +hr: {Bool.and(Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)), U32.is_le(pos, C.hist())) == True{} : Bool}, +sg: Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(os, Lc.WJ(Pk.packr(e, os), 8192n, (pos - C.hist() : U32), os))) == True{} : Bool}, _ => {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lim, e) : C.Cr}>>) -> HTO<d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel>:
  match sg:
    case (+T0, +s1):
      match s1:
        case (+hT0, +eq):
          HTN{T0, hT0, eq, eg, Lhq.ANDL(Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)), U32.is_le(pos, C.hist()), hr)}

def HTC.mk(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +P: Nat, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +seen: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}, +hr: {Bool.and(Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)), U32.is_le(C.hist(), C.hist())) == True{} : Bool}, +sg: Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(Wo.tk(P, os), Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(P, os)))) == True{} : Bool}, _ => {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), W.PHead{}, False{}}, crc, cnt, total, C.hist(), Rr.AMem{seen}, eofr, Rr.RGo{}}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, inb, fuel, lim, e) : C.Cr}>>) -> HTO<d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel>:
  match sg:
    case (+T0, +s1):
      match s1:
        case (+hT0, +eq):
          HTC{T0, hT0, eq, eg, Lhq.ANDL(Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)), U32.is_le(C.hist(), C.hist()), hr)}

def HTD.g(g: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +P: Nat, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +seen: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +h21: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hf: {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}) == True{} : Bool}, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == g : Bool}) -> HTO<d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel>:
  match g:
    case True{}:
      +hr = HRC(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}, em, oc, eg, hf)
      HTC.mk(d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel, eg, hr, Lf3.HT.c(e, h21, os, hO, P, hP, Arr.AR.P2(16n), {==}, Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), pos, hp, from, W.PHead{}, False{}, crc, cnt, total, Rr.AMem{seen}, eofr, Rr.RGo{}, em, oc, xs, nv, inb, eofv, stop, key, t, fuel, lim, e, eg, hr))
    case False{}:
      +hr = HRN(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}, em, oc, eg, hf)
      HTN.mk(d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel, eg, hr, Lf3.HT.n(e, h21, os, hO, P, hP, Arr.AR.P2(16n), {==}, Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), pos, hp, from, W.PHead{}, False{}, crc, cnt, total, Rr.AMem{seen}, eofr, Rr.RGo{}, em, oc, xs, nv, inb, eofv, stop, key, t, fuel, lim, e, eg, hr))

# Exported: HTO from the chain at the hit with the flag True
def HTD(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +P: Nat, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +seen: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +h21: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hf: {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}) == True{} : Bool}) -> HTO<d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel>:
  HTD.g(Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel, hP, h21, hO, hp, hf, {==})




# Exported: the chain c at a hit with the flag True: RM's records at its
# head (as RMH), c itself at that head (ec: C0 of HTO, AMem{seen}, RGo) and
# ch_hit's two cases (HTO)
type HTW<-K: R4.Km, -c: C.Ch, -crc: U32, -cnt: U32, -total: U32, -from: U32, -eofr: Bool, -em: U32, -oc: List<&1, C.Oc>, -eof: Bool, -d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -e: Nat, -lim: U32, -Q: Nat, -G: List<&2, U32>, -out: List<&2, U32>, -m: Nat, -Wb: List<&2, U32>, -P: Nat, -xs: C.Xs, -nv: U32, -inb: U32, -eofv: Bool, -stop: U32, -key: U32, -t: List<&1, C.Sx>, -fuel: Nat> is Data:
  HTW{seen: U32, os: List<&2, U32>, pos: U32, r: Hb.RS, oN: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, done: List<&2, U32>, D: List<&2, U32>, o: List<&2, U32>, tl: List<&2, U32>, o2: List<&2, U32>, pad: List<&2, Bool>, B: Nat,
    efp: {from == pos : U32},
    ow: R4.OW(os, pos, G, lim, Q),
    hI: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool},
    hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool},
    hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool},
    hIB: {Nat.is_lt(B, I) == False{} : Bool},
    htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>},
    hob: {Sp.is_bytes(o) == True{} : Bool},
    hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    hc: {crc == Crc32.list(0, D) : U32},
    hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32},
    hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>},
    gz: R4.NX(K, o, tl, o2),
    hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat},
    ec: {c == C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc} : C.Ch},
    ht: HTO<d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, oc, xs, nv, inb, eofv, stop, key, t, fuel>,
    hem: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool},
    hu: Lr.OUP(U32.to_nat(em), oc, out, G, Wb)}

# the CI chain's facts at its head
def HTI2(+K: R4.Km, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +s: Lsw2.Sd, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +Wb: List<&2, U32>, +P: Nat, +hcf: Lr.CF(P, e, lim, Q),
    -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat,
    +he0: {Nat.is_lt(U32.to_nat(Ln.rpos(Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)})), U32.to_nat(em)) == False{} : Bool}, +hu: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb),
    +hf: {Lhf.rfl(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}) == True{} : Bool},
    +rmh: RMH<K, W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, from, Lr.pa(p), eof, Lsw2.sd(s), d, z, I, N, n, e, lim, Q, G, out, m>) -> HTW<K, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, crc, cnt, total, from, eofr, em, Lp.ocd(l), eof, d, z, I, N, n, e, lim, Q, G, out, m, Wb, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  match rmh:
    case RMH{+seen, +os, +pos, +r, +oN, +fs, +ps, +done, +D, +o, +tl, +o2, +pad, +B, +eat, +est, +ezz, +efp, +ow, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hc, +hcn, +hout, +gz, +hm}:
      match ow:
        case (+hp, +ow1):
          match ow1:
            case (+hol, +hgk):
              +ez = Equal.trans(W.Wz, Lp.zd(x, d, z, I, N, n, e), W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, On.ZSPL(x, d, z, I, N, n, e), ezz)
              +e1 = Equal.cong(W.Wz, C.Ch, zz => C.Ch{Rr.Rd{zz, crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, Lp.zd(x, d, z, I, N, n, e), W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, ez)
              +e2 = Equal.cong(Rr.At, C.Ch, a => C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, a, eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, Lr.pa(p), Rr.AMem{seen}, eat)
              +e3 = Equal.cong(Rr.Rs, C.Ch, q => C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, q}, em, Lp.ocd(l)}, Lsw2.sd(s), Rr.RGo{}, est)
              +ec = Equal.trans(C.Ch, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e1,
          Equal.trans(C.Ch, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e2, e3))
              +hf0 = Equal.trans(Bool, Lhf.rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)}), Lhf.rfl(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}), True{}, Equal.cong(C.Ch, Bool, q => Lhf.rfl(q), C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, Equal.sym(C.Ch, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, ec)), hf)
              +hlim = Lr.CF.hlim(P, e, lim, Q, hcf)
              +hlb = Nt.le.lt(U32.to_nat(lim), Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e), Nt.le.addr(U32.to_nat(lim), 15n), hlim)
              +hO = Nt.lt.succ(Pk.lenn(os), Lk.Bd(e), Nt.le.lt(Pk.lenn(os), U32.to_nat(lim), Lk.Bd(e), hol, hlb))
              HTW{seen, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, efp, (hp, (hol, hgk)), hI, hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hm, ec,
                HTD(d, z, I, N, n, e, lim, P, os, pos, r, seen, crc, cnt, total, from, eofr, em, Lp.ocd(l), xs, nv, inb, eofv, stop, key, t, fuel, Lr.CF.hP(P, e, lim, Q, hcf), Lr.CF.h2(P, e, lim, Q, hcf), hO, hp, hf0),
                (%ez : {Nat.is_lt(U32.to_nat(Ln.rpos(Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)})), U32.to_nat(em)) == False{} : Bool}; he0), hu}

# Exported: HTW for a chain with CI (lswp2's Cs data, its fields) at a hit
# (pat, pgo) with the flag True
def HTI(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +s: Lsw2.Sd, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +hcf: Lr.CF(P, e, lim, Q),
    -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat,
    +hci: Lr.CI(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m),
    +hat: {Ladvn.pat(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}) == True{} : Bool}, +hgo: {Ladvn.pgo(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}) == True{} : Bool}, +hf: {Lhf.rfl(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}) == True{} : Bool})
    -> HTW<K, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, crc, cnt, total, from, eofr, em, Lp.ocd(l), eof, d, z, I, N, n, e, lim, Q, G, out, m, Wb, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  match hci:
    case (+cir, +ci2):
      match ci2:
        case (+he0, +hu):
          HTI2(K, x, p, l, crc, cnt, total, from, em, eofr, s, eof, d, z, I, N, n, e, lim, Q, G, out, m, Wb, P, hcf, xs, nv, inb, eofv, stop, key, t, fuel, he0, hu, hf,
            RMK(K, On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s), d, z, I, N, n, eof, e, lim, Q, G, out, m, (%On.ZSPL(x, d, z, I, N, n, e) : R4.RI(K, Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, d, z, I, N, n, eof, e, lim, Q, G, out, m); cir), hgo, (%On.ZSPL(x, d, z, I, N, n, e) : {Ladvn.pat(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}) == True{} : Bool}; hat)))

