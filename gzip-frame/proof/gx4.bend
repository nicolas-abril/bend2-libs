# Soundness (S6, xgs 4; hand-written): damaged bytes never drive to RDone.
# DNR: for bytes z that SPEC.bend calls damaged, gzip-frame's drive
# (drive.bend's Dr.run) on any requests ss, any fuel, either of inputs_ok's
# modes, never ends RDone. Unlike law source_rejected: no request bound
# (all_ge), no fuel bound and no bound on what the members up to the damage
# decompress to (the output need not be below 2^64 bytes); not "a bad
# status", only "not done" (soundness needs no more).
# The invariant DJ of a drive state: DEnd not done; DQ{q, ..} is the
# request after go ran k steps from the reader gd1's mk describes, with
# gw1's JS (gq1's invariant of source_rejected_any with gwp's PT: eof or
# inputs_ok's second mode) on the state Sv{that reader, Gi{inb, zn, cin}}
# (the size exact: |z|). DST: the drive's step keeps it (go's stop by its
# status: RFull, the window shown and dropped as Sched's win, gw3's JW;
# RDone absurd, gw1's JND; RGo absurd, JNG; RIn, the second mode: as
# Sched's feed, gw7's JF, the fill never short (LGK: the size is exact),
# at the input's end absurd, JNI; damage ends not done). DRW: any fuel.
# ST: the start in both modes (gdt's facts). DNR: the run mode by the
# damage (as gq7's SRA).
import Base
import ../SPEC.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../sched.bend as Sc
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as W
import ../../deflate/deflate.bend as D
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/proof/wu64.bend as Wu
import ../../deflate/proof/wfill.bend as Wf
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words
import ./gs4.bend as R4
import ./gd1.bend as Gq
import ./gds.bend as Gs
import ./gdt.bend as Gt
import ./gdu.bend as Gu
import ./gsf.bend as Gf
import ./gzwf.bend as Wz
import ./gq2.bend as Gq2
import ./gwp.bend as Gp
import ./gw1.bend as Gq1
import ./gw3.bend as Gq3
import ./gw7.bend as G7
import ../../proof-kit/gget.bend as Gg
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Lists
# -----

# a take of at most a list's length is that long
def TKE(+l: List<&2, U32>, +K: Nat, +h: {Nat.is_lt(K, 1n+Pk.lenn(l)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, l, K)) == K : Nat}:
  match l K:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+k):
      Arr.C1.Bool.clash.ft({Pk.lenn(List.take(&2, U32, Nil{}, 1n+k)) == 1n+k : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(k, 0n), True{}, Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Nt.lt0(k)), h))
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+k):
      Equal.cong(Nat, Nat, y => 1n+y, Pk.lenn(List.take(&2, U32, t, k)), k, TKE(t, k, h))

# a drop's length
def DRL(+l: List<&2, U32>, +O: Nat) -> {Pk.lenn(List.drop(&2, U32, l, O)) == Nat.sub(Pk.lenn(l), O) : Nat}:
  match l O:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      DRL(t, p)

# BL.len counts below 2^32 (W: 2^32, kept a variable: a closed 2^32 in a
# conversion is expanded)
def LG32(+xs: List<&2, U32>, +p: U32, +W: Nat, +hW: {Arr.C4.Nat.up(32n, 1n) == W : Nat}, +h: {Nat.is_lt(Nat.add(U32.to_nat(p), Pk.lenn(xs)), W) == True{} : Bool}) -> {U32.to_nat(BL.len_go(xs, p)) == Nat.add(U32.to_nat(p), Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(p), 0n), U32.to_nat(p), Arr.C4.Nat.add_zero(U32.to_nat(p)))
    case Con{+x, +t}:
      +P = U32.to_nat(p)
      +h1 = Nt.le.lt(Nat.add(P, 1n), Nat.add(P, 1n+Pk.lenn(t)), W, Nt.add.le.r(P, 1n, 1n+Pk.lenn(t), {==}), h)
      +h1u = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 1n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(P, 1n), W), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(P, 1n), w), Arr.C4.Nat.up(32n, 1n), W, hW), h1)
      +e1 = Wf.UADD(p, 1, P, 1n, {==}, {==}, h1u)
      +ea = Arr.C4.Nat.add_assoc(P, 1n, Pk.lenn(t))
      +e2 = Equal.trans(Nat, Nat.add(U32.to_nat((p + 1 : U32)), Pk.lenn(t)), Nat.add(Nat.add(P, 1n), Pk.lenn(t)), Nat.add(P, 1n+Pk.lenn(t)), Equal.cong(Nat, Nat, y => Nat.add(y, Pk.lenn(t)), U32.to_nat((p + 1 : U32)), Nat.add(P, 1n), e1), ea)
      +h2 = Wf.RWL(Nat.add(U32.to_nat((p + 1 : U32)), Pk.lenn(t)), Nat.add(P, 1n+Pk.lenn(t)), W, True{}, e2, h)
      Equal.trans(Nat, U32.to_nat(BL.len_go(t, (p + 1 : U32))), Nat.add(U32.to_nat((p + 1 : U32)), Pk.lenn(t)), Nat.add(P, 1n+Pk.lenn(t)), LG32(t, (p + 1 : U32), W, hW, h2), e2)

# Exported: the drive's fill is never short: as many bytes as the size
# (exact) leaves after off, at most room
def LGK(+z: List<&2, U32>, +off: U64.U64, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +room: U32, +W: Nat, +hW: {Arr.C4.Nat.up(32n, 1n) == W : Nat})
    -> {BL.len(Sc.fill(z, off, U64.clamp(U64.sub_sat(zn, off), room))) == U64.clamp(U64.sub_sat(zn, off), room) : U32}:
  +kk = U64.clamp(U64.sub_sat(zn, off), room)
  +K = U32.to_nat(kk)
  +O = U64.to_nat(off)
  +L = Pk.lenn(z)
  +hS = Wu.SUBS(zn, off, L, O, hzn, {==})
  +hK1 = Equal.trans(Nat, K, Nat.min(U64.to_nat(U64.sub_sat(zn, off)), U32.to_nat(room)), Nat.min(Nat.sub(L, O), U32.to_nat(room)), Wu.CLL(U64.sub_sat(zn, off), room), Equal.cong(Nat, Nat, y => Nat.min(y, U32.to_nat(room)), U64.to_nat(U64.sub_sat(zn, off)), Nat.sub(L, O), hS))
  +hKle = Nt.le.rw(K, Nat.min(Nat.sub(L, O), U32.to_nat(room)), Nat.sub(L, O), hK1, Wu.MINA(Nat.sub(L, O), U32.to_nat(room)))
  +hD = DRL(z, O)
  +hKd = Nt.le.rwb(K, Nat.sub(L, O), Pk.lenn(List.drop(&2, U32, z, O)), Equal.sym(Nat, Pk.lenn(List.drop(&2, U32, z, O)), Nat.sub(L, O), hD), hKle)
  +hT = TKE(List.drop(&2, U32, z, O), K, hKd)
  +hu = Equal.trans(Bool, Nat.is_lt(K, W), Nat.is_lt(K, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(K, w), W, Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), W, hW)), Nt.u.val(kk))
  +hb = Wf.RWL(Nat.add(0n, Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, O), K))), K, W, True{}, hT, hu)
  +hL = Equal.trans(Nat, U32.to_nat(BL.len(Sc.fill(z, off, kk))), Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, O), K)), K, LG32(List.take(&2, U32, List.drop(&2, U32, z, O), K), 0, W, hW, hb), hT)
  Nt.uinj(BL.len(Sc.fill(z, off, kk)), kk, hL)

# the array of a window read out is the array handed in
def gba(g: Dr.Gb) -> List<&2, U32>:
  match g:
    case Dr.Gb{a, acc}:
      acc

def GBT(+k: Nat, +t: Arr.D.BT, +acc: List<&2, U32>, +j: U32) -> {Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), acc}, j) == Dr.Gb{Arr.AR.toArr(t), gba(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), acc}, j))} : Dr.Gb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +e0 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.wb_of(r, ((j .&. 3) << 3n : U32)), Array.get(U32, Arr.AR.toArr(t), (j >> 2n : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), Gg.gget(t, (j >> 2n : U32)))
      +e1 = Equal.cong(Array<U32> & U32, Dr.Gb, r => Dr.get_bytes(p, Dr.gb_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), e0)
      +ih = GBT(p, t, gba(Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc)), (j + 1 : U32))
      Equal.trans(Dr.Gb, Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j), Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), Dr.Gb{Arr.AR.toArr(t), gba(Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j))}, e1, Equal.trans(Dr.Gb, Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), Dr.Gb{Arr.AR.toArr(t), gba(Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)))}, Dr.Gb{Arr.AR.toArr(t), gba(Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j))}, ih, Equal.cong(Dr.Gb, Dr.Gb, w => Dr.Gb{Arr.AR.toArr(t), gba(w)}, Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j), Equal.sym(Dr.Gb, Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j), Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), e1))))

# Bools
# -----

def AND2(-p: Bool, -q: Bool, +hp: {p == True{} : Bool}, +hq: {q == True{} : Bool}) -> {Bool.and(p, q) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(p, q), q, True{}, Equal.cong(Bool, Bool, x => Bool.and(x, q), p, True{}, hp), hq)

def ORN(e: Bool) -> {Bool.or(Bool.not(e), e) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

# a full first window of Cn - 16 bytes holds more than 1056
def HB1(e: Bool, +N: Nat, +Cn: Nat, +h4: {Nat.is_lt(4095n, Cn) == True{} : Bool}, +h: {Bool.or(e, Nat.is_eq(Nat.add(16n, N), Cn)) == True{} : Bool}) -> {Bool.or(e, Nat.is_lt(1056n, N)) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      +eC = Pk.eq.true(Nat.add(16n, N), Cn, h)
      +h5 = Equal.trans(Bool, Nat.is_lt(4095n, Nat.add(16n, N)), Nat.is_lt(4095n, Cn), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(4095n, y), Nat.add(16n, N), Cn, eC), h4)
      Nt.le.lt(1056n, 4079n, N, {==}, h5)

# The drive's invariant
# ---------------------

# the request of a state
def safter(v: Sc.Sv) -> Rr.Gq:
  match v:
    case Sc.Sv{r, g}:
      Rr.gs_after(r, g)


# Exported
def DJ(+K: R4.Km, ds: Dr.Ds, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +cin: U32, +d: Nat, +lim: U32, +Q: Nat) -> Data:
  match ds:
    case Dr.DEnd{+acc, st}:
      {Sc.is_done(st) == False{} : Bool}
    case Dr.DQ{q, +ss, +base, +acc}:
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, Gq.RX, x => Sigma<&2, &2, Nat, I => Sigma<&2, &2, Nat, N => Sigma<&2, &2, U32, n => Sigma<&2, &2, U64.U64, inb => Sigma<&2, &2, U64.U64, b => Sigma<&2, &2, Nat, c =>
      Sigma<&2, &2, {q == Rr.gs_after(Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, zn, cin}) : Rr.Gq}, _ =>
      Gq1.JS(K, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, b, c)>>>>>>>>>

# the step's goal from a reader
def DJS(+K: R4.Km, r: Rr.Rd, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +cin: U32, +d: Nat, +lim: U32, +Q: Nat) -> Data:
  DJ(K, Dr.dstep(lim, Rr.gs_after(r, Rr.Gi{inb, zn, cin}), z, ss, base, acc), z, out, zn, cin, d, lim, Q)

# a state with JS whose request is q, the size exact: DJ
def JX(+K: R4.Km, -r: Rr.Rd, +g: Rr.Gi, -q: Rr.Gq, +hq: {q == Rr.gs_after(r, g) : Rr.Gq}, +zn: U64.U64, +hs: {Rr.gi_size(g) == zn : U64.U64}, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +b: U64.U64, +c: Nat, +js: Gq1.JS(K, Sc.Sv{r, g}, z, out, d, cin, lim, Q, b, c))
    -> DJ(K, Dr.DQ{q, ss, base, acc}, z, out, zn, cin, d, lim, Q):
  match js:
    case (+k, q0):
      match q0:
        case (+x, q1):
          match q1:
            case (+m, q2):
              match q2:
                case (+I, q3):
                  match q3:
                    case (+N, q4):
                      match q4:
                        case (+n, q5):
                          match q5:
                            case (+eof, q6):
                              match q6:
                                case (+inb, q7):
                                  match q7:
                                    case (+size, q8):
                                      match q8:
                                        case (+G, q9):
                                          match q9:
                                            case (+hr, q10):
                                              match q10:
                                                case (+hg, q11):
                                                  +hs2 = Equal.trans(U64.U64, size, Rr.gi_size(g), zn, Equal.cong(Rr.Gi, U64.U64, y => Rr.gi_size(y), Rr.Gi{inb, size, cin}, g, Equal.sym(Rr.Gi, g, Rr.Gi{inb, size, cin}, hg)), hs)
                                                  +eg = Equal.trans(Rr.Gi, g, Rr.Gi{inb, size, cin}, Rr.Gi{inb, zn, cin}, hg, Equal.cong(U64.U64, Rr.Gi, y => Rr.Gi{inb, y, cin}, size, zn, hs2))
                                                  +ev = Equal.trans(Sc.Sv, Sc.Sv{r, g}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, zn, cin}}, Equal.cong(Rr.Rd, Sc.Sv, y => Sc.Sv{y, g}, r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr), Equal.cong(Rr.Gi, Sc.Sv, y => Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), y}, g, Rr.Gi{inb, zn, cin}, eg))
                                                  +hq2 = Equal.trans(Rr.Gq, q, Rr.gs_after(r, g), Rr.gs_after(Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, zn, cin}), hq, Equal.cong(Sc.Sv, Rr.Gq, v => safter(v), Sc.Sv{r, g}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, zn, cin}}, ev))
                                                  (k, (x, (I, (N, (n, (inb, (b, (c, (hq2, Gq1.JSE(K, Sc.Sv{r, g}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, zn, cin}}, ev, z, out, d, cin, lim, Q, b, c, js))))))))))

# The drive's step
# ----------------

# DJ moved along an equation
def DJE(+K: R4.Km, -a: Dr.Ds, -b: Dr.Ds, +e: {a == b : Dr.Ds}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, h: DJ(K, a, z, out, zn, cin, d, lim, Q)) -> DJ(K, b, z, out, zn, cin, d, lim, Q):
  %e : DJ(K, _, z, out, zn, cin, d, lim, Q)
  h

# a window shown at the input's end ends the drive done: absurd
def DWD(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, g: Dr.Gb, +n: U32, -s: Rr.Gs, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +nd: {True{} == False{} : Bool}) -> DJ(K, Dr.dw_win(g, n, True{}, s, ss, base, acc, lim), z, out, zn, cin, d, lim, Q):
  match g:
    case Dr.Gb{a, bs}:
      nd

def DSF.c(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +t: Arr.D.BT, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof: Bool, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +ss: List<&2, U32>, +want: U32, +ss2: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, jw: Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}, want, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(jb, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}), want)) : U64.U64}, _ => {cW == Nat.add(jc, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}), want), 0))) : Nat}>>>>, +E: {Dr.dstep(lim, Rr.gs_after(Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc) == Dr.DQ{Rr.gs_after(Rr.more(Rr.slide(Rr.put(Arr.AR.toArr(t), Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}), Rr.drop_for(pos, want)), lim), Rr.Gi{inb, zn, cin}), ss2, U64.add_u32(base, Rr.drop_for(pos, want)), Con{Dr.Wv{base, List.reverse(&2, U32, gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0)))}, acc}} : Dr.Ds}) -> DJS(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  match jw:
    case (+bW, w1):
      match w1:
        case (+cW, w2):
          match w2:
            case (+jsW, +w3):
              DJE(K, Dr.DQ{Rr.gs_after(Rr.more(Rr.slide(Rr.put(Arr.AR.toArr(t), Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}), Rr.drop_for(pos, want)), lim), Rr.Gi{inb, zn, cin}), ss2, U64.add_u32(base, Rr.drop_for(pos, want)), Con{Dr.Wv{base, List.reverse(&2, U32, gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0)))}, acc}}, Dr.dstep(lim, Rr.gs_after(Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), Equal.sym(Dr.Ds, Dr.dstep(lim, Rr.gs_after(Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), Dr.DQ{Rr.gs_after(Rr.more(Rr.slide(Rr.put(Arr.AR.toArr(t), Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}), Rr.drop_for(pos, want)), lim), Rr.Gi{inb, zn, cin}), ss2, U64.add_u32(base, Rr.drop_for(pos, want)), Con{Dr.Wv{base, List.reverse(&2, U32, gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0)))}, acc}}, E), z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, JX(K, Rr.more(Rr.slide(Rr.put(Arr.AR.toArr(t), Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}), Rr.drop_for(pos, want)), lim), Rr.Gi{inb, zn, cin}, Rr.gs_after(Rr.more(Rr.slide(Rr.put(Arr.AR.toArr(t), Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}), Rr.drop_for(pos, want)), lim), Rr.Gi{inb, zn, cin}), {==}, zn, {==}, ss2, U64.add_u32(base, Rr.drop_for(pos, want)), Con{Dr.Wv{base, List.reverse(&2, U32, gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0)))}, acc}, z, out, d, cin, lim, Q, bW, cW, jsW))

# the output window full: shown and slid as Sched's win (gw3's JW)
def DSF.b(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +t: Arr.D.BT, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +ss: List<&2, U32>, +want: U32, +ss2: List<&2, U32>, +ea: {Dr.ask(ss) == (want, ss2) : U32 & List<&2, U32>}, +base: U64.U64, +acc: List<&2, Dr.Wv>, js: Gq1.JS(K, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, jb, jc)) -> DJS(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  +e1 = Equal.cong(Dr.Gb, Dr.Ds, gb => Dr.dw_win(gb, pos, False{}, Rr.Gs{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}, ss, base, acc, lim), Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, GBT(U32.to_nat(pos), t, [], 0))
  +e2 = Equal.cong(U32 & List<&2, U32>, Dr.Ds, q => Dr.dw_next(q, Arr.AR.toArr(t), pos, Rr.Gs{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}, base, Con{Dr.Wv{base, List.reverse(&2, U32, gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0)))}, acc}, lim), Dr.ask(ss), (want, ss2), ea)
  +E = Equal.trans(Dr.Ds, Dr.dstep(lim, Rr.gs_after(Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), Dr.dw_next(Dr.ask(ss), Arr.AR.toArr(t), pos, Rr.Gs{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}, base, Con{Dr.Wv{base, List.reverse(&2, U32, gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0)))}, acc}, lim), Dr.DQ{Rr.gs_after(Rr.more(Rr.slide(Rr.put(Arr.AR.toArr(t), Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}), Rr.drop_for(pos, want)), lim), Rr.Gi{inb, zn, cin}), ss2, U64.add_u32(base, Rr.drop_for(pos, want)), Con{Dr.Wv{base, List.reverse(&2, U32, gba(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0)))}, acc}}, e1, e2)
  DSF.c(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, t, br, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, ss, want, ss2, base, acc, Gq3.JW(K, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, hQ, h28, hl, jb, jc, js, want, {==}), E)

def DSF(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +t: Arr.D.BT, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +base: U64.U64, +acc: List<&2, Dr.Wv>, +ss: List<&2, U32>, js: Gq1.JS(K, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, jb, jc)) -> DJS(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  match ss:
    case Nil{}:
      DSF.b(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, t, br, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, [], 4294967295, [], {==}, base, acc, js)
    case Con{+h, +tl}:
      DSF.b(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, t, br, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, Con{h, tl}, h, tl, {==}, base, acc, js)

# input asked: in the second mode Sched's feed (gw7's JF), the fill never
# short (LGK); else at the input's end, absurd (gw1's JNI)
def DSI.c(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +t: Arr.D.BT, A: Array<U32>, +bb: U32, +n: U32, +buf: U32, +bc: U32, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, m: Bool, +hm: {Gp.M1(cin, d) == m : Bool}, js: Gq1.JS(K, Sc.Sv{Rr.Rd{W.Wz{D.Br{A, bb, n, buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, jb, jc)) -> DJS(K, Rr.Rd{W.Wz{D.Br{A, bb, n, buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  match m:
    case False{}:
      Gq1.JNI(DJS(K, Rr.Rd{W.Wz{D.Br{A, bb, n, buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q), K, Sc.Sv{Rr.Rd{W.Wz{D.Br{A, bb, n, buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, hQ, h28, hl, jb, jc, js, {==}, hm)
    case True{}:
      +h9 = Arr.BP.and.l(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), hm)
      +hr = Arr.BP.and.r(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), hm)
      +h28b = Arr.BP.and.l(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), hr)
      +hce = Arr.BP.and.r(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), hr)
      +hcB = Wt.BCN(cin, d, Wt.LT29b(d, h28), hce)
      jf = G7.JF(K, Sc.Sv{Rr.Rd{W.Wz{D.Br{A, bb, n, buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, hQ, h9, h28b, hl, hz, hcB, jb, jc, js, {==})
      +hL = LGK(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), zn, hzn, (cin - 16 - Wf.fn1(n, (bb - (bc >> 3n) : U32)) : U32), Arr.C4.Nat.up(32n, 1n), {==})
      +hlt = Equal.trans(Bool, U32.is_lt(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Nat.is_lt(U32.to_nat(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), U32.to_nat(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin))), False{}, Arr.AR.u32.lt(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Pk.lt.irrefl(U32.to_nat(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin))))
      +e1 = Equal.cong(U32, Sc.Sv, y => Sc.Sv{Rr.more(Rr.Rd{W.Wz{D.Br{Dr.put_bytes(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), W.shift(A, Wf.fsw((bb - (bc >> 3n) : U32)), n), Wf.fn1(n, (bb - (bc >> 3n) : U32))), (bb - Wf.fsw((bb - (bc >> 3n) : U32)) : U32), (Wf.fn1(n, (bb - (bc >> 3n) : U32)) + y : U32), buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(Sc.sized(U32.is_lt(y, Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), y))), Wf.fn1(n, (bb - (bc >> 3n) : U32))), y), Rr.gi_size(Sc.sized(U32.is_lt(y, Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), y)))), Rr.RIn{}}, lim), Sc.sized(U32.is_lt(y, Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), y))}, BL.len(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin))), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin), hL)
      +e2 = Equal.cong(Bool, Sc.Sv, c => Sc.Sv{Rr.more(Rr.Rd{W.Wz{D.Br{Dr.put_bytes(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), W.shift(A, Wf.fsw((bb - (bc >> 3n) : U32)), n), Wf.fn1(n, (bb - (bc >> 3n) : U32))), (bb - Wf.fsw((bb - (bc >> 3n) : U32)) : U32), (Wf.fn1(n, (bb - (bc >> 3n) : U32)) + Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin) : U32), buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(Sc.sized(c, Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)))), Wf.fn1(n, (bb - (bc >> 3n) : U32))), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.gi_size(Sc.sized(c, Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin))))), Rr.RIn{}}, lim), Sc.sized(c, Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)))}, U32.is_lt(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), False{}, hlt)
      +e = Equal.trans(Sc.Sv, Sc.feed(Sc.Sv{Rr.Rd{W.Wz{D.Br{A, bb, n, buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}}, z, lim), Sc.Sv{Rr.more(Rr.Rd{W.Wz{D.Br{Dr.put_bytes(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), W.shift(A, Wf.fsw((bb - (bc >> 3n) : U32)), n), Wf.fn1(n, (bb - (bc >> 3n) : U32))), (bb - Wf.fsw((bb - (bc >> 3n) : U32)) : U32), (Wf.fn1(n, (bb - (bc >> 3n) : U32)) + Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin) : U32), buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(Sc.sized(U32.is_lt(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)))), Wf.fn1(n, (bb - (bc >> 3n) : U32))), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.gi_size(Sc.sized(U32.is_lt(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin))))), Rr.RIn{}}, lim), Sc.sized(U32.is_lt(Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)))}, Sc.Sv{Rr.more(Rr.Rd{W.Wz{D.Br{Dr.put_bytes(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), W.shift(A, Wf.fsw((bb - (bc >> 3n) : U32)), n), Wf.fn1(n, (bb - (bc >> 3n) : U32))), (bb - Wf.fsw((bb - (bc >> 3n) : U32)) : U32), (Wf.fn1(n, (bb - (bc >> 3n) : U32)) + Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin) : U32), buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(Sc.sized(False{}, Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)))), Wf.fn1(n, (bb - (bc >> 3n) : U32))), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), Rr.gi_size(Sc.sized(False{}, Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin))))), Rr.RIn{}}, lim), Sc.sized(False{}, Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)))}, e1, e2)
      +jsF = Gq1.JSE(K, Sc.feed(Sc.Sv{Rr.Rd{W.Wz{D.Br{A, bb, n, buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}}, z, lim), Sc.Sv{Rr.more(Rr.Rd{W.Wz{D.Br{Dr.put_bytes(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), W.shift(A, Wf.fsw((bb - (bc >> 3n) : U32)), n), Wf.fn1(n, (bb - (bc >> 3n) : U32))), (bb - Wf.fsw((bb - (bc >> 3n) : U32)) : U32), (Wf.fn1(n, (bb - (bc >> 3n) : U32)) + Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin) : U32), buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, U64.eq(U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), zn), Rr.RIn{}}, lim), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}}, e, z, out, d, cin, lim, Q, jb, 1n+jc, jf)
      JX(K, Rr.more(Rr.Rd{W.Wz{D.Br{Dr.put_bytes(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), W.shift(A, Wf.fsw((bb - (bc >> 3n) : U32)), n), Wf.fn1(n, (bb - (bc >> 3n) : U32))), (bb - Wf.fsw((bb - (bc >> 3n) : U32)) : U32), (Wf.fn1(n, (bb - (bc >> 3n) : U32)) + Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin) : U32), buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, U64.eq(U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), zn), Rr.RIn{}}, lim), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}, Rr.gs_after(Rr.more(Rr.Rd{W.Wz{D.Br{Dr.put_bytes(Sc.fill(z, Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), W.shift(A, Wf.fsw((bb - (bc >> 3n) : U32)), n), Wf.fn1(n, (bb - (bc >> 3n) : U32))), (bb - Wf.fsw((bb - (bc >> 3n) : U32)) : U32), (Wf.fn1(n, (bb - (bc >> 3n) : U32)) + Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin) : U32), buf, bc}, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, U64.eq(U64.add_u32(Wf.goff(inb, n, (bb - (bc >> 3n) : U32)), Gf.gk(zn, inb, n, (bb - (bc >> 3n) : U32), cin)), zn), Rr.RIn{}}, lim), Rr.Gi{Wf.gi1(inb, (bb - (bc >> 3n) : U32)), zn, cin}), {==}, zn, {==}, ss, base, acc, z, out, d, cin, lim, Q, jb, 1n+jc, jsF)

def DSI(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +t: Arr.D.BT, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, js: Gq1.JS(K, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, jb, jc)) -> DJS(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RIn{}}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  match br:
    case D.Br{A, +bb, +n, +buf, +bc}:
      DSI.c(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, t, A, bb, n, buf, bc, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, ss, base, acc, Gp.M1(cin, d), {==}, js)

# by the stop's status
def DSR.t(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +t: Arr.D.BT, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, st: Rr.Rs, js: Gq1.JS(K, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, st}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, jb, jc)) -> DJS(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, st}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  match st:
    case Rr.RFull{}:
      DSF(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, t, br, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, base, acc, ss, js)
    case Rr.RDone{}:
      DWD(K, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, Dr.get_bytes(U32.to_nat(pos), Dr.Gb{Arr.AR.toArr(t), []}, 0), pos, Rr.Gs{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RDone{}}, Rr.Gi{inb, zn, cin}}, ss, base, acc, Gq1.JND(K, hk, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RDone{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, hQ, h28, hl, jb, jc, js))
    case Rr.RGo{}:
      Gq1.JNG(DJS(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RGo{}}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q), K, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RGo{}}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, hQ, h28, hl, jb, jc, js, {==})
    case Rr.RIn{}:
      DSI(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, t, br, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, ss, base, acc, js)
    case Rr.RBadCrc{}:
      {==}
    case Rr.RBadSize{}:
      {==}
    case Rr.RBadData{}:
      {==}

# the output array as a tree's (gget reads it back)
def DSR.x(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -ob: Array<U32>, p: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == ob : Array<U32>}>, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, st: Rr.Rs, js: Gq1.JS(K, Sc.Sv{Rr.Rd{W.Wz{br, ob, pos, ph, last}, crc, cnt, total, from, at, eof, st}, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, jb, jc)) -> DJS(K, Rr.Rd{W.Wz{br, ob, pos, ph, last}, crc, cnt, total, from, at, eof, st}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  match p:
    case (+t, +et):
      %et : DJS(K, Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, at, eof, st}, inb, ss, base, acc, z, out, zn, cin, d, lim, Q)
      +ev = Equal.cong(Array<U32>, Sc.Sv, a => Sc.Sv{Rr.Rd{W.Wz{br, a, pos, ph, last}, crc, cnt, total, from, at, eof, st}, Rr.Gi{inb, zn, cin}}, ob, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), ob, et))
      DSR.t(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, t, br, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, ss, base, acc, st, Gq1.JSE(K, Sc.Sv{Rr.Rd{W.Wz{br, ob, pos, ph, last}, crc, cnt, total, from, at, eof, st}, Rr.Gi{inb, zn, cin}}, Sc.Sv{Rr.Rd{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, crc, cnt, total, from, at, eof, st}, Rr.Gi{inb, zn, cin}}, ev, z, out, d, cin, lim, Q, jb, jc, js))

# Exported: one step from a stop with JS
def DSR(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +inb: U64.U64, +jb: U64.U64, +jc: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, r: Rr.Rd, js: Gq1.JS(K, Sc.Sv{r, Rr.Gi{inb, zn, cin}}, z, out, d, cin, lim, Q, jb, jc)) -> DJS(K, r, inb, ss, base, acc, z, out, zn, cin, d, lim, Q):
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
      match zz:
        case W.Wz{br, ob, +pos, ph, last}:
          DSR.x(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, ob, Gg.TOFS(ob), br, pos, ph, last, crc, cnt, total, from, at, eof, inb, jb, jc, ss, base, acc, st, js)

# Exported: DJ holds after one step
def DS(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -q: Rr.Gq, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, dj: DJ(K, Dr.DQ{q, ss, base, acc}, z, out, zn, cin, d, lim, Q)) -> DJ(K, Dr.dstep(lim, q, z, ss, base, acc), z, out, zn, cin, d, lim, Q):
  match dj:
    case (+k, q0):
      match q0:
        case (+x, q1):
          match q1:
            case (+I, q2):
              match q2:
                case (+N, q3):
                  match q3:
                    case (+n, q4):
                      match q4:
                        case (+inb, q5):
                          match q5:
                            case (+jb, q6):
                              match q6:
                                case (+jc, q7):
                                  match q7:
                                    case (+hq, js):
                                      %Equal.sym(Rr.Gq, q, Rr.gs_after(Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, zn, cin}), hq) : DJ(K, Dr.dstep(lim, _, z, ss, base, acc), z, out, zn, cin, d, lim, Q)
                                      DSR(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, inb, jb, jc, ss, base, acc, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), js)

# the end of a run
def dvend(v: Dr.Dv) -> Rr.Rs:
  match v:
    case Dr.Dv{wins, end}:
      end

# Exported: from DJ, any fuel: the drive does not end done
def DRW(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, fuel: Nat, ds: Dr.Ds, dj: DJ(K, ds, z, out, zn, cin, d, lim, Q)) -> {Sc.is_done(dvend(Dr.drive(fuel, ds, z, lim))) == False{} : Bool}:
  match fuel ds:
    case 0n Dr.DEnd{acc, st}:
      dj
    case 1n+p Dr.DEnd{acc, st}:
      dj
    case 0n Dr.DQ{q, +ss, +base, +acc}:
      {==}
    case 1n+p Dr.DQ{q, +ss, +base, +acc}:
      DRW(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, p, Dr.dstep(lim, q, z, ss, base, acc), DS(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, h28, hl, hz, q, ss, base, acc, dj))

# The start
# ---------

# an equation by reflexivity, its sides not unfolded
def RFL(-A: Type, -a: A) -> {a == a : A}:
  {==}

def ORR2(e: Bool, -m: Bool, +hm: {m == True{} : Bool}) -> {Bool.or(e, m) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      hm

# the first request (gds's HQ0) with JS (as gq2's JST; PT from the mode)
def STC(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(K, True{}, z, out), +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +k0: U32, +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k0)) == False{} : Bool}, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +lim: U32, +hl: {Rr.out_lim() == lim : U32},
    +hN: {Nat.is_lt(Nat.add(16n, U32.to_nat(k0)), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(U64.eq(U64.from_u32(k0), zn), Nat.is_lt(1056n, U32.to_nat(k0))) == True{} : Bool}, +hP: {Bool.or(U64.eq(U64.from_u32(k0), zn), Gp.M1(cin, d)) == True{} : Bool}, +ss: List<&2, U32>, +fuel: Nat)
    -> {Sc.is_done(dvend(Dr.drive(fuel, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k0)), Array.new(U32, d, 0), 0), k0, zn, cin, lim), ss, U64.zero(), []}, z, lim))) == False{} : Bool}:
  +L = Pk.lenn(z)
  +hd = Wt.LT29(d, hd29)
  +h2 = Wt.LT29b(d, hd29)
  +hNB = Nt.lelt(U32.to_nat(k0), Nat.add(15n, U32.to_nat(k0)), Lk.Bd(d), Nt.le.addl(15n, U32.to_nat(k0)), hN)
  +hq = Gs.HQ0(z, d, hd, h2, k0, hNB, zn, cin, lim)
  +eE = Wu.EQ(U64.from_u32(k0), zn, U32.to_nat(k0), L, Wu.FROM32(k0), hzn)
  +hE = Equal.trans(Bool, Bool.or(Bool.not(U64.eq(U64.from_u32(k0), zn)), Nat.is_eq(U32.to_nat(k0), L)), Bool.or(Bool.not(Nat.is_eq(U32.to_nat(k0), L)), Nat.is_eq(U32.to_nat(k0), L)), True{}, Equal.cong(Bool, Bool, e => Bool.or(Bool.not(e), Nat.is_eq(U32.to_nat(k0), L)), U64.eq(U64.from_u32(k0), zn), Nat.is_eq(U32.to_nat(k0), L), eE), ORN(Nat.is_eq(U32.to_nat(k0), L)))
  +hsz = Equal.trans(Bool, Nat.is_lt(U64.to_nat(zn), L), Nat.is_lt(L, L), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, L), U64.to_nat(zn), L, hzn), Pk.lt.irrefl(L))
  DRW(K, hk, z, out, zn, hzn, cin, d, lim, Q, hQ, hd29, hl, hz, fuel, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k0)), Array.new(U32, d, 0), 0), k0, zn, cin, lim), ss, U64.zero(), []},
    (Nat.add(U32.to_nat(k0), 8n), (Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, U64.eq(U64.from_u32(k0), zn)}, (0n, (U32.to_nat(k0), (k0, (U64.zero(), (U64.zero(), (0n, (hq,
      (Nat.add(U32.to_nat(k0), 8n), (Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, U64.eq(U64.from_u32(k0), zn)}, (Nat.add(3n, Nat.sub(U32.to_nat(k0), 0n)), (0n, (U32.to_nat(k0), (k0, (U64.eq(U64.from_u32(k0), zn), (U64.zero(), (zn, ([], (RFL(Rr.Rd, Rr.go(Nat.add(U32.to_nat(k0), 8n), Gq.mk(Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, U64.eq(U64.from_u32(k0), zn)}, d, z, 0n, U32.to_nat(k0), k0, 18n), lim)), ({==}, ((({==}, ({==}, (0n, (0, ([], (0, ([], (z, (out, ({==}, ({==}, ({==}, (Nt.lt0(U32.to_nat(k0)), (({==}, ({==}, {==})), ({==}, ({==}, (Wt.DROP0(z), (ch, {==})))))))))))))))))), (Gs.M38(U32.to_nat(k0)), ({==}, ({==}, (hzI, (hE, (hsz, (hN, (hB, hP))))))))))))))))))))))))))))))))

# the run's start in inputs_ok's two modes (as gdt's TOPG)
def STM(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(K, True{}, z, out), +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +cin: U32, +d: Nat, +din: Nat, +lim: U32, +hl: {Rr.out_lim() == lim : U32}, +ss: List<&2, U32>, +fuel: Nat, a: Bool, +ha: {Bool.and(U64.lt(zn, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))))) == a : Bool}, +h: {Bool.or(a, Bool.and(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))))) == True{} : Bool})
    -> {Sc.is_done(dvend(Dr.drive(fuel, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))), Array.new(U32, d, 0), 0), U64.clamp(zn, (cin - 16 : U32)), zn, cin, lim), ss, U64.zero(), []}, z, lim))) == False{} : Bool}:
  match a:
    case True{}:
      +c1 = Arr.BP.and.l(U64.lt(zn, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d)))), ha)
      +r1 = Arr.BP.and.r(U64.lt(zn, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d)))), ha)
      +hd29 = Arr.BP.and.l(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), r1)
      +h3 = Arr.BP.and.r(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), r1)
      +h2 = Wt.LT29b(d, hd29)
      +he = Gt.WEOF(zn, cin, Pk.lenn(z), hzn, c1)
      +hB = Equal.cong(Bool, Bool, e => Bool.or(e, Nat.is_lt(1056n, U32.to_nat(U64.clamp(zn, (cin - 16 : U32))))), U64.eq(U64.from_u32(U64.clamp(zn, (cin - 16 : U32))), zn), True{}, he)
      +hP = Equal.cong(Bool, Bool, e => Bool.or(e, Gp.M1(cin, d)), U64.eq(U64.from_u32(U64.clamp(zn, (cin - 16 : U32))), zn), True{}, he)
      STC(K, hk, z, out, ch, hz, zn, hzn, cin, U64.clamp(zn, (cin - 16 : U32)), Gt.KZ(z, zn, cin, hzn), d, hd29, S.p2(15n), {==}, lim, hl, Gt.A16W(zn, cin, Pk.lenn(z), hzn, c1, d, h2, h3), hB, hP, ss, fuel)
    case False{}:
      +b0 = Arr.BP.and.l(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))), h)
      +r0 = Arr.BP.and.r(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))), h)
      +b1 = Arr.BP.and.l(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din))), r0)
      +r1 = Arr.BP.and.r(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din))), r0)
      +b2 = Arr.BP.and.l(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)), r1)
      +b3 = Arr.BP.and.r(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)), r1)
      +edd = Pk.eq.true(d, din, b0)
      +b1d = Equal.trans(Bool, Nat.is_lt(9n, d), Nat.is_lt(9n, din), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(9n, x), d, din, edd), b1)
      +b2d = Equal.trans(Bool, Nat.is_lt(d, 28n), Nat.is_lt(din, 28n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 28n), d, din, edd), b2)
      +b3d = Equal.trans(Bool, U32.is_eq(cin, U32.shln(4, d)), U32.is_eq(cin, U32.shln(4, din)), True{}, Equal.cong(Nat, Bool, x => U32.is_eq(cin, U32.shln(4, x)), d, din, edd), b3)
      +hd29 = Nt.lt.succ(d, 28n, b2d)
      +h2 = Wt.LT29b(d, hd29)
      +hC = Wt.BCN(cin, d, h2, b3d)
      +h4 = Gt.A4K(d, b1d)
      +hM = AND2(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), b1d, AND2(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), b2d, b3d))
      STC(K, hk, z, out, ch, hz, zn, hzn, cin, U64.clamp(zn, (cin - 16 : U32)), Gt.KZ(z, zn, cin, hzn), d, hd29, S.p2(15n), {==}, lim, hl, Gt.K16W(zn, cin, Pk.lenn(z), hzn, Lk.Bd(d), hC, h4), HB1(U64.eq(U64.from_u32(U64.clamp(zn, (cin - 16 : U32))), zn), U32.to_nat(U64.clamp(zn, (cin - 16 : U32))), Lk.Bd(d), h4, Gt.HOR(zn, cin, Pk.lenn(z), hzn, Lk.Bd(d), hC, h4)), ORR2(U64.eq(U64.from_u32(U64.clamp(zn, (cin - 16 : U32))), zn), Gp.M1(cin, d), hM), ss, fuel)

# Dr.run in a damage mode: not done
def STR(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(K, True{}, z, out), +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +din: Nat, +inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}, +fuel: Nat)
    -> {Sc.is_done(dvend(Dr.run(fuel, z, ss, d, cin, din))) == False{} : Bool}:
  +zn = U64.from_nat(List.length(&2, U32, z))
  +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), Pk.lenn(z), Wu.FROMNAT(List.length(&2, U32, z), U64.up(64n, 1n), {==}, Wf.RWL(List.length(&2, U32, z), Pk.lenn(z), U64.up(64n, 1n), True{}, Wu.LENL(z), hz)), Wu.LENL(z))
  STM(K, hk, z, out, ch, hz, zn, hzn, cin, d, din, Rr.out_lim(), {==}, ss, fuel, Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, d))))), {==}, inp)

# Exported: damaged bytes (SPEC.bend's Damaged) never drive to RDone, for
# any requests and fuel, in either of inputs_ok's modes (the run mode by
# the damage, as gq7's SRA)
def DNR(+z: List<&2, U32>, +out: List<&2, U32>, v: Gz.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +din: Nat, +inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}, +fuel: Nat)
    -> {Sc.is_done(dvend(Dr.run(fuel, z, ss, d, cin, din))) == False{} : Bool}:
  match v:
    case Gz.NoBytes{+hb, +ho0}:
      STR(R4.KNo{}, {==}, z, out, hb, hz, ss, d, cin, din, inp, fuel)
    case Gz.Stray{+t, +k, +hne, +hid}:
      STR(R4.KDm{}, {==}, z, out, R4.SY{t, k, hne, Wz.IDH(t, hid), Gu.MTB(z, out, t, isb, k)}, hz, ss, d, cin, din, inp, fuel)
    case Gz.BadHeader{+t, +k, +cm, +flg, +rest, +ht, +bad}:
      +hne = Equal.cong(List<&2, U32>, Bool, l => List.is_empty(&2, U32, l), t, List.append(&2, U32, [31, 139, cm, flg], rest), ht)
      STR(R4.KDm{}, {==}, z, out, R4.SY{t, k, hne, Wz.BHH(t, cm, flg, rest, ht, bad), Gu.MTB(z, out, t, isb, k)}, hz, ss, d, cin, din, inp, fuel)
    case Gz.BadHcrc{+t, +k, +flg, +hfl, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +hs, +c0, +c1, +hbad, +rest, +ht}:
      STR(R4.KHc{}, {==}, z, out, Gu.HBC(z, out, t, k, flg, hfl, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht, isb), hz, ss, d, cin, din, inp, fuel)
    case Gz.BadCheck{+o1, +rest, +k, +body, +o2, +tail, +good, +crc, +isize, +hr, +bad, +ho0}:
      STR(R4.KBad{Pk.lenn(tail), crc, isize}, {==}, z, out, R4.BC{o1, rest, k, body, o2, tail, good, hr, bad, ho0, {==}}, hz, ss, d, cin, din, inp, fuel)

# Exported: hence a run that ends RDone was not on damaged bytes
def DNV(+z: List<&2, U32>, +out: List<&2, U32>, v: Gz.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +din: Nat, +inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}, +fuel: Nat, +wins: List<&2, Dr.Wv>, +hv: {Dr.run(fuel, z, ss, d, cin, din) == Dr.Dv{wins, Rr.RDone{}} : Dr.Dv})
    -> {True{} == False{} : Bool}:
  Equal.trans(Bool, True{}, Sc.is_done(dvend(Dr.run(fuel, z, ss, d, cin, din))), False{}, Equal.cong(Dr.Dv, Bool, x => Sc.is_done(dvend(x)), Dr.Dv{wins, Rr.RDone{}}, Dr.run(fuel, z, ss, d, cin, din), Equal.sym(Dr.Dv, Dr.run(fuel, z, ss, d, cin, din), Dr.Dv{wins, Rr.RDone{}}, hv)), DNR(z, out, v, isb, hz, ss, d, cin, din, inp, fuel))
