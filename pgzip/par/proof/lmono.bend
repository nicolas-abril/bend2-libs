# The reader never moves back (PAR-PLAN.md 5, step 10's gap), the slice:
# a slice of window.bend that leaves the decoder stopped (the end, a full
# window, short input) leaves its reader as it was; every other one reads
# bits (wstep's prog). Here the first half: a stopped slice's reader is
# its input's (SAME), and so is its view of the input (EQV).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/fast.bend as F
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wstep.bend as Ws
import ../../../proof-kit/nat.bend as Nt

# Stopped states
# --------------

# a phase a run stops at (a rejection, PEnd with last False, is not one:
# no slice of a valid stream ends there)
def sph(ph: W.Ph, +last: Bool) -> Bool:
  match ph:
    case W.PEnd{}:
      last
    case W.PFull{q}:
      True{}
    case W.PIn{q}:
      True{}
    case W.PHead{}:
      False{}
    case W.PHuf{hs}:
      False{}
    case W.PSto{l}:
      False{}

def stay(z: W.Wz) -> Bool:
  match z:
    case W.Wz{br, out, +pos, ph, +last}:
      sph(ph, last)

# the reader's byte, buffer and bit count
def zrb(br: D.Br) -> Hb.RS:
  match br:
    case D.Br{a, +bp, +n, +buf, +bc}:
      Hb.RS{bp, buf, bc, 0n, 0n}

def zr(z: W.Wz) -> Hb.RS:
  match z:
    case W.Wz{br, out, +pos, ph, +last}:
      zrb(br)

def bro(r: D.Br & U32) -> Hb.RS:
  match r:
    case (br, +b):
      zrb(br)

# Slices that go on are not stopped
# ---------------------------------

def WHG(empty: Bool, -br: D.Br, -out: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {stay(W.wh_go(empty, br, out, pos, len, last)) == False{} : Bool}:
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def WHN(ok: Bool, -br: D.Br, -out: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {stay(W.wh_nlen(ok, br, out, pos, len, last)) == False{} : Bool}:
  match ok:
    case True{}:
      WHG(U32.is_eq(len, 0), br, out, pos, len, last)
    case False{}:
      {==}

def WHL(r: D.Br & U32, -out: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {stay(W.wh_left(r, out, pos, len, last)) == False{} : Bool}:
  match r:
    case (br, +nlen):
      WHN(U32.is_eq(nlen, U32.xor(len, 65535)), br, out, pos, len, last)

def WHS(r: D.Br & U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wh_stored(r, out, pos, last)) == False{} : Bool}:
  match r:
    case (br, +len):
      WHL(D.br_bitsx(16n, br), out, pos, len, last)

def WKK(ok: Bool, -ll: Array<U32>, -dl: Array<U32>, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_kk(ok, ll, dl, br, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def WKL(a: Array<U32> & Bool, b: Array<U32> & Bool, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_kl(a, b, br, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match a:
    case (ll, +okl):
      match b:
        case (dl, +okd):
          WKK(Bool.and(okl, okd), ll, dl, br, nlit, ndist, out, pos, last)

def WDS(r: Array<U32> & Array<U32>, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_dist(r, br, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match r:
    case (ll, dl):
      WKL(D.code_ok(ll, nlit), D.code_ok(dl, ndist), br, nlit, ndist, out, pos, last)

def WDT(r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_tables(r, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match r:
    case (br, lens):
      WDS(D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, out, pos, last)

def WDE2(ok: Bool, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_endc(ok, br, lens, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match ok:
    case True{}:
      WDT((br, lens), nlit, ndist, out, pos, last)
    case False{}:
      {==}

def WDE(st: D.Dl, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_end(st, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match st:
    case D.Dl{dy, h, +more}:
      match dy:
        case D.Dy{br, lens, +i, +n, +prev}:
          WDE2(U32.is_eq(i, n), br, lens, nlit, ndist, out, pos, last)

def WCK(ok: Bool, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_clk(ok, cl_lens, br, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match ok:
    case True{}:
      WDE(D.rl_loopc(U32.to_nat(((nlit + ndist : U32) + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, (nlit + ndist : U32), 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist, out, pos, last)
    case False{}:
      {==}

def WCL(r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_cl(r, br, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match r:
    case (cl_lens, +ok):
      WCK(ok, cl_lens, br, nlit, ndist, out, pos, last)

def WDB(cl: D.Dy, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_body(cl, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match cl:
    case D.Dy{br, cl_lens, +i, +k, +prev}:
      WCL(D.code_ok(cl_lens, 19), br, nlit, ndist, out, pos, last)

def WDC(r: D.Br & U32, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_hclen(r, nlit, ndist, out, pos, last)) == False{} : Bool}:
  match r:
    case (br, +hclen):
      WDB(D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, out, pos, last)

def WDD(r: D.Br & U32, +nlit: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_hdist(r, nlit, out, pos, last)) == False{} : Bool}:
  match r:
    case (br, +hdist):
      WDC(D.br_bits(4n, br), nlit, (hdist + 1 : U32), out, pos, last)

def WDN(ok: Bool, br: D.Br, +hlit: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_nlit(ok, br, hlit, out, pos, last)) == False{} : Bool}:
  match ok:
    case True{}:
      WDD(D.br_bits(5n, br), (hlit + 257 : U32), out, pos, last)
    case False{}:
      {==}

def WDH(r: D.Br & U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wd_hlit(r, out, pos, last)) == False{} : Bool}:
  match r:
    case (br, +hlit):
      WDN(U32.is_lt(hlit, 30), br, hlit, out, pos, last)

def WHR(stored: Bool, fixed: Bool, br: D.Br, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wh_run(stored, fixed, br, out, pos, last)) == False{} : Bool}:
  match stored, fixed:
    case True{}, k:
      WHS(D.br_bitsx(16n, D.br_align(br)), out, pos, last)
    case False{}, True{}:
      {==}
    case False{}, False{}:
      WDH(D.br_bits(5n, br), out, pos, last)

def WHT(ok: Bool, br: D.Br, -out: Array<U32>, +pos: U32, +hd: U32) -> {stay(W.wh_type(ok, br, out, pos, hd)) == False{} : Bool}:
  match ok:
    case True{}:
      WHR(U32.is_eq((hd >> 1n : U32), 0), U32.is_eq((hd >> 1n : U32), 1), br, out, pos, U32.is_eq((hd .&. 1 : U32), 1))
    case False{}:
      {==}

def WHH(r: D.Br & U32, -out: Array<U32>, +pos: U32) -> {stay(W.wh_head(r, out, pos)) == False{} : Bool}:
  match r:
    case (br, +hd):
      WHT(U32.is_lt(hd, 6), br, out, pos, hd)

def WCO(cd: D.Cd) -> {stay(W.wc_of(cd)) == False{} : Bool}:
  match cd:
    case D.Cd{st, hs, done}:
      match st:
        case D.Inf{br, out, +cap, +pos, +last}:
          match done:
            case True{}:
              {==}
            case False{}:
              {==}

def WEN(b: Bool, -br: D.Br, -out: Array<U32>, +pos: U32, +last: Bool) -> {stay(W.wc_end(b, br, out, pos, last)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def WCOc(cd: D.Cd) -> {stay(W.wc_ofc(cd)) == False{} : Bool}:
  match cd:
    case D.Cd{st, hs, done}:
      match st:
        case D.Inf{br, out, +cap, +pos, +last}:
          match done:
            case True{}:
              WEN(U32.is_eq(cap, 0), br, out, pos, last)
            case False{}:
              {==}

def WGO(+mfl: U32, fast: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool) -> {stay(W.wc_go(fast, k, br, out, pos, hs, last, mfl)) == False{} : Bool}:
  match fast:
    case True{}:
      WCOc(F.codes(k, br, out, pos, hs, last, mfl))
    case False{}:
      WCO(D.codes(U32.to_nat(k), D.Cd{D.Inf{br, out, k, pos, last}, hs, False{}}))

def WSO(st: D.Inf, +rest: U32) -> {stay(W.ws_of(st, rest)) == False{} : Bool}:
  match st:
    case D.Inf{br, out, +cap, +pos, +last}:
      WHG(U32.is_eq(rest, 0), br, out, pos, rest, last)

# Stopped slices keep the reader
# ------------------------------

def FT(-A: Type, -b: Bool, +h0: {b == False{} : Bool}, +h1: {b == True{} : Bool}) -> A:
  Nt.clash.ft(A, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, h0), h1))

def SHD(ok: Bool, br: D.Br, -out: Array<U32>, +pos: U32, +h: {stay(W.sl_head(ok, br, out, pos)) == True{} : Bool}) -> {zr(W.sl_head(ok, br, out, pos)) == zrb(br) : Hb.RS}:
  match ok:
    case True{}:
      FT({zr(W.sl_head(True{}, br, out, pos)) == zrb(br) : Hb.RS}, stay(W.wh_head(D.br_bits(3n, br), out, pos)), WHH(D.br_bits(3n, br), out, pos), h)
    case False{}:
      {==}

def SHL(r: D.Br & U32, -out: Array<U32>, +pos: U32, +eof: Bool, +h: {stay(W.sl_hd(r, out, pos, eof)) == True{} : Bool}) -> {zr(W.sl_hd(r, out, pos, eof)) == bro(r) : Hb.RS}:
  match r:
    case (br, +b):
      SHD(U32.is_le(D.pick(eof, 1, 1024), b), br, out, pos, h)

def WCR(+mfl: U32, full: Bool, short: Bool, fast: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +h: {stay(W.wc_run(full, short, fast, k, br, out, pos, hs, last, mfl)) == True{} : Bool}) -> {zr(W.wc_run(full, short, fast, k, br, out, pos, hs, last, mfl)) == zrb(br) : Hb.RS}:
  match full, short:
    case True{}, x:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      FT({zr(W.wc_run(False{}, False{}, fast, k, br, out, pos, hs, last, mfl)) == zrb(br) : Hb.RS}, stay(W.wc_go(fast, k, br, out, pos, hs, last, mfl)), WGO(mfl, fast, k, br, out, pos, hs, last), h)

def SHF(+mfl: U32, fast: Bool, r: D.Br & U32, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +lim: U32, +h: {stay(W.sl_huf(fast, r, out, pos, hs, last, lim, mfl)) == True{} : Bool}) -> {zr(W.sl_huf(fast, r, out, pos, hs, last, lim, mfl)) == bro(r) : Hb.RS}:
  match r:
    case (br, +b):
      +kr = (W.room(pos, lim) / 258 : U32)
      +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
      WCR(mfl, U32.is_eq(kr, 0), U32.is_eq(W.min(kr, ki), 0), fast, W.min(kr, ki), br, out, pos, hs, last, h)

def WSR(full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, out: Array<U32>, +pos: U32, +last: Bool, +h: {stay(W.ws_run(full, short, m, left, br, out, pos, last)) == True{} : Bool}) -> {zr(W.ws_run(full, short, m, left, br, out, pos, last)) == zrb(br) : Hb.RS}:
  match full, short:
    case True{}, x:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      FT({zr(W.ws_run(False{}, False{}, m, left, br, out, pos, last)) == zrb(br) : Hb.RS}, stay(W.ws_of(D.stored_tail(D.stored_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last}), m), (left - m : U32))), WSO(D.stored_tail(D.stored_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last}), m), (left - m : U32)), h)

def SST(r: D.Br & U32, out: Array<U32>, +pos: U32, +left: U32, +last: Bool, +lim: U32, +eof: Bool, +h: {stay(W.sl_sto(r, out, pos, left, last, lim, eof)) == True{} : Bool}) -> {zr(W.sl_sto(r, out, pos, left, last, lim, eof)) == bro(r) : Hb.RS}:
  match r:
    case (br, +bb):
      +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
      +rr = W.room(pos, lim)
      +m = W.min(W.min(left, rr), a)
      WSR(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, br, out, pos, last, h)

# Exported: a slice from a snapshot that leaves the decoder stopped keeps
# its reader
def SAME(+mfl: U32, fast: Bool, s: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, out: Array<U32>, +pos: U32, +lim: U32, +eof: Bool, +h: {stay(W.slice(fast, Ws.sph(s), W.avail(Hb.BR(d, rs, n, Ws.srd(s)), eof), out, pos, Ws.slast(s), lim, eof, mfl)) == True{} : Bool}) -> {zr(W.slice(fast, Ws.sph(s), W.avail(Hb.BR(d, rs, n, Ws.srd(s)), eof), out, pos, Ws.slast(s), lim, eof, mfl)) == zrb(Hb.BR(d, rs, n, Ws.srd(s))) : Hb.RS}:
  match s:
    case Ws.SE{+r, +o, +ps}:
      {==}
    case Ws.SH{+r, +o, +fs, +ps, last}:
      match last:
        case True{}:
          {==}
        case False{}:
          SHL(W.avail(Hb.BR(d, rs, n, r), eof), out, pos, eof, h)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      SHF(mfl, fast, W.avail(Hb.BR(d, rs, n, r), eof), out, pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, lim, h)
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      SST(W.avail(Hb.BR(d, rs, n, Hb.RS{p, 0, 0, P, 0n}), eof), out, pos, left, fin, lim, eof, h)

# The view
# --------

def vz(+rs: List<&2, U32>, +E: Nat, +x: Hb.RS) -> List<&2, Bool>:
  Rd.VW(rs, E, U32.to_nat(Hb.rpos(x)), U32.to_nat(Hb.rcnt(x)), Hb.rbuf(x))

def RVZ(+d: Nat, +X: List<&2, U32>, +n: U32, +rs: List<&2, U32>, +E: Nat, +r: Hb.RS, +h: {Hb.rinv(r) == True{} : Bool}) -> {Hb.rview(rs, E, r) == vz(rs, E, zrb(Hb.BR(d, X, n, r))) : List<&2, Bool>}:
  +eP = Equal.sym(Nat, U32.to_nat(Hb.rpos(r)), Hb.rP(r), Hb.ri.P(r, h))
  +eC = Equal.sym(Nat, U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Hb.ri.C(r, h))
  Equal.trans(List<&2, Bool>, Rd.VW(rs, E, Hb.rP(r), Hb.rC(r), Hb.rbuf(r)), Rd.VW(rs, E, U32.to_nat(Hb.rpos(r)), Hb.rC(r), Hb.rbuf(r)), Rd.VW(rs, E, U32.to_nat(Hb.rpos(r)), U32.to_nat(Hb.rcnt(r)), Hb.rbuf(r)),
    Equal.cong(Nat, List<&2, Bool>, p => Rd.VW(rs, E, p, Hb.rC(r), Hb.rbuf(r)), Hb.rP(r), U32.to_nat(Hb.rpos(r)), eP),
    Equal.cong(Nat, List<&2, Bool>, c => Rd.VW(rs, E, U32.to_nat(Hb.rpos(r)), c, Hb.rbuf(r)), Hb.rC(r), U32.to_nat(Hb.rcnt(r)), eC))

# Exported: two readers alike: the same view
def EQV(+d: Nat, +X: List<&2, U32>, +n: U32, +rs: List<&2, U32>, +E: Nat, +r1: Hb.RS, +r2: Hb.RS, +h1: {Hb.rinv(r1) == True{} : Bool}, +h2: {Hb.rinv(r2) == True{} : Bool}, +e: {zrb(Hb.BR(d, X, n, r1)) == zrb(Hb.BR(d, X, n, r2)) : Hb.RS}) -> {Nat.is_lt(S.blen(Hb.rview(rs, E, r1)), 1n+S.blen(Hb.rview(rs, E, r2))) == True{} : Bool}:
  +ev = Equal.trans(List<&2, Bool>, Hb.rview(rs, E, r1), vz(rs, E, zrb(Hb.BR(d, X, n, r1))), Hb.rview(rs, E, r2), RVZ(d, X, n, rs, E, r1, h1),
    Equal.trans(List<&2, Bool>, vz(rs, E, zrb(Hb.BR(d, X, n, r1))), vz(rs, E, zrb(Hb.BR(d, X, n, r2))), Hb.rview(rs, E, r2), Equal.cong(Hb.RS, List<&2, Bool>, x => vz(rs, E, x), zrb(Hb.BR(d, X, n, r1)), zrb(Hb.BR(d, X, n, r2)), e),
      Equal.sym(List<&2, Bool>, Hb.rview(rs, E, r2), vz(rs, E, zrb(Hb.BR(d, X, n, r2))), RVZ(d, X, n, rs, E, r2, h2))))
  Nt.le.rw(S.blen(Hb.rview(rs, E, r1)), S.blen(Hb.rview(rs, E, r2)), S.blen(Hb.rview(rs, E, r2)), Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), Hb.rview(rs, E, r1), Hb.rview(rs, E, r2), ev), Nt.le.refl(S.blen(Hb.rview(rs, E, r2))))
