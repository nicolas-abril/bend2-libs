# The chain where ch_res takes the regions over (lful2's FULT: the reader
# array Array.new(U32, 0n, 0), the window packr(e1, os), at a block head
# with a member's floor AMem{seen}) as lac's Sm, for lhit2's ACR: the first
# job taken over does not look at seen (accept sets the floor to 32 KiB),
# so it may be read as AMem{32768}, sta's (ACS.g, ST0, SM0).
import Base
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lpk.bend as Lpk
import ./lac.bend as La
import ./lgr.bend as Lg1
import ./lja.bend as Lj
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./lres.bend as Rs
import ./lput0.bend as Lp0
import ../../../proof-kit/lists.bend as Lk

# lac's ADB, ACQ, ACS at any floor
def ADB.g(+seen: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, +fuel: Nat, +lim: U32, +e: Nat) -> {C.adv(fuel, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base), (((bp + base) << 3n) - cnt : U32)), lim, e, (((bp + base) << 3n) - cnt : U32), base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}} : C.Pp}:
  %Equal.sym(Bool, U32.is_le((((bp + base) << 3n) - cnt : U32), (((bp + base) << 3n) - cnt : U32)), True{}, La.LEQ((((bp + base) << 3n) - cnt : U32))) : {C.adv(fuel, C.Av{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}, _}, lim, e, (((bp + base) << 3n) - cnt : U32), base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}} : C.Pp}
  La.ADV1(fuel, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}, lim, e, (((bp + base) << 3n) - cnt : U32), base)

def ACQ.g(+seen: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, -y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +e: Nat, +hk: {key == (((bp + base) << 3n) - cnt : U32) : U32}) -> {C.ac_at(C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}}, y, ps, c2, k, inb, eof, key, base, e) == C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb} : C.Cb}:
  %Equal.sym(Bool, U32.is_eq((((bp + base) << 3n) - cnt : U32), key), True{}, Lpk.UEQ((((bp + base) << 3n) - cnt : U32), key, Equal.sym(U32, key, (((bp + base) << 3n) - cnt : U32), hk))) : {C.ac_hit(_, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, y, ps, c2, k, inb, eof, base, e) == C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb} : C.Cb}
  {==}

def ACS.g(+seen: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, -y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, -t: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +hk: {key == (((bp + base) << 3n) - cnt : U32) : U32})
    -> {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb}, e, False{}, fuel, lim, vs) : C.Ce}:
  %ACQ.g(seen, a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, y, ps, c2, k, inb, eof, vs, key, e, hk) : {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, _, e, False{}, fuel, lim, vs) : C.Ce}
  %ADB.g(seen, a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, fuel, lim, e) : {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, C.ac_at(_, y, ps, c2, k, inb, eof, key, base, e), e, False{}, fuel, lim, vs) : C.Ce}
  %hk : {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, C.ac_at(C.adv(fuel, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base), _), lim, e, _, base), y, ps, c2, k, inb, eof, key, base, e), e, False{}, fuel, lim, vs) : C.Ce}
  {==}

# Exported: the first job taken over from a chain at the floor seen is
# the same as from it at sta's floor
def ST0(+seen: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, -y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, -t: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +hk: {key == (((bp + base) << 3n) - cnt : U32) : U32})
    -> {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) : C.Ce}:
  Equal.trans(C.Ce, C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end),
    C.ac_list(t, C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb}, e, False{}, fuel, lim, vs),
    C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end),
    ACS.g(seen, a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, y, ps, c2, k, inb, eof, vs, key, t, e, fst, fuel, lim, end, hk),
    Equal.sym(C.Ce, C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end),
      C.ac_list(t, C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb}, e, False{}, fuel, lim, vs),
      La.ACS(a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, y, ps, c2, k, inb, eof, vs, key, t, e, fst, fuel, lim, end, hk)))

# the first job's key is q (there is one)
def KH(js: List<&1, C.Jr>, +q: U32) -> Data:
  match js:
    case Nil{}:
      {True{} == False{} : Bool}
    case Con{C.Jr{y, ps, c2, k, inb, eof, vs, +key}, t}:
      {key == q : U32}

# Exported: ST0 over any list whose first job's key is where the chain stands
def ST1(+seen: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, js: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +hk: KH(js, (((bp + base) << 3n) - cnt : U32)))
    -> {C.ac_list(js, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(js, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) : C.Ce}:
  match js:
    case Nil{}:
      Arr.C1.Bool.clash.tf({C.ac_list([], C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{seen}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list([], C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) : C.Ce}, hk)
    case Con{C.Jr{y, +ps, +c2, +k, +inb, +eof, +vs, +key}, t}:
      ST0(seen, a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, y, ps, c2, k, inb, eof, vs, key, t, e, fst, fuel, lim, end, hk)

# the chain FULT hands to ch_res, as lac's Sm (its member's bytes D)
def sm0(+bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +D: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, +inb: U32) -> La.Sm:
  La.Sm{Arr.BTL{0}, bp, nn, buf, bc, w, pos, D, total, from, eofr, em, [], inb}

# Exported: the jobs js taken over by ch_res from FULT's chain (at a block
# head, its CRC and count those of D, js's first key where it stands) are
# taken over from lac's sm0
def SM0(+seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +D: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32, js: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32,
    +hc: {crc == Crc32.list(0, D) : U32}, +hn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hk: KH(js, La.sq(sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb))))
    -> {C.ac_list(js, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, e, fst, fuel, lim, end) == C.ac_list(js, La.sta(sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), oc), e, fst, fuel, lim, end) : C.Ce}:
  %Equal.sym(U32, crc, Crc32.list(0, D), hc) : {C.ac_list(js, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, _, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, e, fst, fuel, lim, end) == C.ac_list(js, La.sta(sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), oc), e, fst, fuel, lim, end) : C.Ce}
  %Equal.sym(U32, cnt, U32.from_nat(List.length(&2, U32, D)), hn) : {C.ac_list(js, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, Crc32.list(0, D), _, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, e, fst, fuel, lim, end) == C.ac_list(js, La.sta(sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), oc), e, fst, fuel, lim, end) : C.Ce}
  ST1(seen, Array.new(U32, 0n, 0), bp, nn, buf, bc, Arr.AR.toArr(w), pos, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eofr, em, oc, inb, js, e, fst, fuel, lim, end, hk)

# Exported: lhit2's AR (a region's jobs taken over from s0) from FULT's
# chain as sm0
def ACH(+seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +D: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32,
    +z: List<&2, U32>, rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb2: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>,
    +hc: {crc == Crc32.list(0, D) : U32}, +hn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hk: KH(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb2, eof, vs}, jl}, rest), La.sq(sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb))),
    +Q: Nat, +X0: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>,
    +ar: Lh2.AR(z, sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), oc, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb2, eof, vs, e1, os, Dz, Q, X0, W, G))
    -> Sigma<&2, &2, List<&2, La.Rm>, rs => Sigma<&2, &2, La.Sm, s => Sigma<&2, &2, La.RC<sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), rs, s>, _ => Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool}, _ =>
      Sigma<&2, &2, {C.ac_list(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb2, eof, vs}, jl}, rest), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, e, fst, fuel, lim, end) == C.ac_list(rest, Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), e, False{}, fuel, lim, vs) : C.Ce}, _ =>
      Sigma<&2, &2, {Pk.lenn(W) == Q : Nat}, _ => Lp0.BYL(e1, Q, X0, rs, Lk.lapp(W, G))>>>>>>>:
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
                          (rs, (s, (rc, (y, (hy, (Equal.trans(C.Ce, C.ac_list(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb2, eof, vs}, jl}, rest), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, e, fst, fuel, lim, end),
                        C.ac_list(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb2, eof, vs}, jl}, rest), La.sta(sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), oc), e, fst, fuel, lim, end),
                        C.ac_list(rest, Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), e, False{}, fuel, lim, vs),
                        SM0(seen, bp, nn, buf, bc, w, pos, crc, cnt, D, total, from, eofr, em, oc, inb, Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb2, eof, vs}, jl}, rest), e, fst, fuel, lim, end, hc, hn, hk), eq), bw))))))
