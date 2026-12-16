# COR.bend's corollaries (xsd 1's draft) against the landed spec_damaged
# (soundness plan S0, xsd 3): word for word the draft's defs, with `dmg`
# no longer a parameter but the proved law (gu4) under the statement
# gzip-frame/LAWS.bend gives it. The soundness laws are still parameters
# (not landed); dr_end is the draft's (SDEFS.bend), and pgzip's dec is a
# parameter `dec` (any function of its type), so nothing here imports pgzip.
import Base
import ../../deflate/SPEC.bend as S
import ../SPEC.bend as G
import ../drive.bend as Dr
import ../sched.bend as Sc
import ../reader.bend as Rr
import ../gzip.bend as Gz
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../u64/u64.bend as U64
import ../../deflate/proof/spec.bend as Sm
import ./gu4.bend as Gu4

# spec_damaged, as gzip-frame/LAWS.bend states it
def dmg(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Damaged<z, out>, +o: List<&2, U32>, +g: G.Gzip<z, o>) -> Empty:
  Gu4.damaged(Sm.p2(15n), {==}, z, out, v, o, g)

# the drive ended: done or a bad status (SDEFS.bend)
def dr_end(v: Dr.Dv) -> Bool:
  match v:
    case Dr.Dv{wins, end}:
      match end:
        case Rr.RDone{}:
          True{}
        case Rr.RBadCrc{}:
          True{}
        case Rr.RBadSize{}:
          True{}
        case Rr.RBadData{}:
          True{}
        case _:
          False{}

# Case splits that keep the equation of the value split on
# --------------------------------------------------------

def ok_gv(g: Gz.Gv, k: @a: Array<U32> -> @n: U32 -> {g == Gz.GzOk{a, n} : Gz.Gv} -> Empty) -> {Gz.passed(g) == False{} : Bool}:
  match g:
    case Gz.GzOk{a, n}:
      Empty.absurd({Gz.passed(Gz.GzOk{a, n}) == False{} : Bool}, k(a, n, {==}))
    case Gz.GzBadCrc{}:
      {==}
    case Gz.GzBadSize{}:
      {==}
    case Gz.GzBadData{}:
      {==}

def ok_done(b: Bool, k: {b == True{} : Bool} -> Empty) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, k({==}))
    case False{}:
      {==}

def ok_st(st: Rr.Rs, k: {Sc.is_done(st) == True{} : Bool} -> Empty) -> {Sc.is_done(st) == False{} : Bool}:
  ok_done(Sc.is_done(st), k)

def ok_end(end: Rr.Rs, wins: List<&2, Dr.Wv>, k: @w: List<&2, Dr.Wv> -> {Dr.Dv{wins, end} == Dr.Dv{w, Rr.RDone{}} : Dr.Dv} -> Empty, e: {dr_end(Dr.Dv{wins, end}) == True{} : Bool}) -> {Dr.bad(Dr.Dv{wins, end}) == True{} : Bool}:
  match end:
    case Rr.RDone{}:
      Empty.absurd({Dr.bad(Dr.Dv{wins, Rr.RDone{}}) == True{} : Bool}, k(wins, {==}))
    case Rr.RBadCrc{}:
      {==}
    case Rr.RBadSize{}:
      {==}
    case Rr.RBadData{}:
      {==}
    case Rr.RGo{}:
      e
    case Rr.RFull{}:
      e
    case Rr.RIn{}:
      e

# a drive's end: done (then absurd), or dr_end says it is bad
def ok_dv(v: Dr.Dv, k: @wins: List<&2, Dr.Wv> -> {v == Dr.Dv{wins, Rr.RDone{}} : Dr.Dv} -> Empty, e: {dr_end(v) == True{} : Bool}) -> {Dr.bad(v) == True{} : Bool}:
  match v:
    case Dr.Dv{wins, end}:
      ok_end(end, wins, w => h => k(w, h), e)

# a gzip file of a damaged z: absurd
def rj_gz(+z: List<&2, U32>, s: Sigma<&2, &2, List<&2, U32>, o => G.Gzip<z, o>>, +out: List<&2, U32>, +v: G.Damaged<z, out>) -> Empty:
  match s:
    case (o, g):
      dmg(z, out, v, o, g)

# gzip-frame's rejected
# ---------------------
# from verified_sound and spec_damaged: a damaged z decoded in memory is
# not GzOk (GzOk would make z a gzip file, which no damaged z is)
def rejected(
    sound: @+z: List<&2, U32> -> @+isb: {S.is_bytes(z) == True{} : Bool} -> @+okz: {BL.large(z) == True{} : Bool} -> @+d: Nat -> @+hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool} -> @+room: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool} -> @a: Array<U32> -> @+n: U32 -> @+hv: {Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z)) == Gz.GzOk{a, n} : Gz.Gv} -> Sigma<&2, &2, List<&2, U32>, out => G.Gzip<z, out>>,
    +z: List<&2, U32>, +out: List<&2, U32>, +v: G.Damaged<z, out>, +isb: {S.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +room: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Gz.passed(Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z))) == False{} : Bool}:
  ok_gv(Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z)), a => n => e => rj_gz(z, sound(z, isb, okz, d, hd, room, a, n, e), out, v))

# gzip-frame's source_rejected_any
# --------------------------------
def source_rejected_any(
    sound: @+z: List<&2, U32> -> @+isb: {S.is_bytes(z) == True{} : Bool} -> @+hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool} -> @+lim: U32 -> @+hl: {Rr.out_lim() == lim : U32} -> @-s: Sc.Sv -> @h: Sc.Reach<z, lim, s> -> @+hd: {Sc.done(s) == True{} : Bool} -> Sigma<&2, &2, List<&2, U32>, out => G.Gzip<z, out>>,
    +z: List<&2, U32>, +out: List<&2, U32>, +v: G.Damaged<z, out>, +isb: {S.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +lim: U32, +hl: {Rr.out_lim() == lim : U32}, s: Sc.Sv, h: Sc.Reach<z, lim, s>) -> {Sc.done(s) == False{} : Bool}:
  ok_done(Sc.done(s), e => rj_gz(z, sound(z, isb, hz, lim, hl, s, h, e), out, v))

# gzip-frame's source_rejected: source_sound and spec_damaged say the drive
# does not end done; source_ends (liveness) that it ends done or bad
def source_rejected(
    sound: @+z: List<&2, U32> -> @+isb: {S.is_bytes(z) == True{} : Bool} -> @+hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool} -> @+ss: List<&2, U32> -> @+d: Nat -> @+cin: U32 -> @+din: Nat -> @+inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool} -> @+fuel: Nat -> @+wins: List<&2, Dr.Wv> -> @+hv: {Dr.run(fuel, z, ss, d, cin, din) == Dr.Dv{wins, Rr.RDone{}} : Dr.Dv} -> Sigma<&2, &2, List<&2, U32>, out => G.Gzip<z, out>>,
    ends: @+z: List<&2, U32> -> @+isb: {S.is_bytes(z) == True{} : Bool} -> @+hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool} -> @+ss: List<&2, U32> -> @+big: {Dr.all_ge(ss, 32768) == True{} : Bool} -> @+d: Nat -> @+cin: U32 -> @+din: Nat -> @+inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool} -> @+P: Nat -> @+hp: {Arr.AR.P2(20n) == P : Nat} -> @+fuel: Nat -> @+hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool} -> {dr_end(Dr.run(fuel, z, ss, d, cin, din)) == True{} : Bool},
    +z: List<&2, U32>, +out: List<&2, U32>, +v: G.Damaged<z, out>, +isb: {S.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +big: {Dr.all_ge(ss, 32768) == True{} : Bool}, +d: Nat, +cin: U32, +din: Nat, +inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}, +P: Nat, +hp: {Arr.AR.P2(20n) == P : Nat}, +fuel: Nat, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool}) -> {Dr.bad(Dr.run(fuel, z, ss, d, cin, din)) == True{} : Bool}:
  ok_dv(Dr.run(fuel, z, ss, d, cin, din), w => e => rj_gz(z, sound(z, isb, hz, ss, d, cin, din, inp, fuel, w, e), out, v), ends(z, isb, hz, ss, big, d, cin, din, inp, P, hp, fuel, hf))

# pgzip's par_rejects (PAR-PLAN.md 1), in dec's (out, status) form
# ----------------------------------------------------------------
def par_rejects(
    dec: Nat -> List<&2, U32> -> U32 -> U32 -> List<&2, U32> & Rr.Rs,
    sound: @+z: List<&2, U32> -> @+isb: {S.is_bytes(z) == True{} : Bool} -> @+okz: {BL.large(z) == True{} : Bool} -> @+hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool} -> @+tout: U32 -> @+k: U32 -> @+fuel: Nat -> @+o: List<&2, U32> -> @-st: Rr.Rs -> @+hv: {dec(fuel, z, tout, k) == (o, st) : List<&2, U32> & Rr.Rs} -> @+hd: {Sc.is_done(st) == True{} : Bool} -> G.Gzip<z, o>,
    +z: List<&2, U32>, +out: List<&2, U32>, +v: G.Damaged<z, out>, +isb: {S.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}, +tout: U32, +k: U32, +fuel: Nat, +o: List<&2, U32>, st: Rr.Rs, +hv: {dec(fuel, z, tout, k) == (o, st) : List<&2, U32> & Rr.Rs}) -> {Sc.is_done(st) == False{} : Bool}:
  ok_st(st, e => dmg(z, out, v, o, sound(z, isb, okz, hz, tout, k, fuel, o, st, hv, e)))

# The parallel decoder's bug (xpb 10), as a consequence: ANY z that is no
# gzip file under SPEC.bend (whatever its CRCs: the evil file's member with
# symbol 287 has no Inflate at all, so no Member, no Gzip) is never done.
# The evil file was done at 4 and 10 threads: par_sound was false for that
# program, and stays false today for files whose trailers match what the
# decoders make of invalid data (laws.md, fuzz results).
def par_invalid(
    dec: Nat -> List<&2, U32> -> U32 -> U32 -> List<&2, U32> & Rr.Rs,
    sound: @+z: List<&2, U32> -> @+isb: {S.is_bytes(z) == True{} : Bool} -> @+okz: {BL.large(z) == True{} : Bool} -> @+hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool} -> @+tout: U32 -> @+k: U32 -> @+fuel: Nat -> @+o: List<&2, U32> -> @-st: Rr.Rs -> @+hv: {dec(fuel, z, tout, k) == (o, st) : List<&2, U32> & Rr.Rs} -> @+hd: {Sc.is_done(st) == True{} : Bool} -> G.Gzip<z, o>,
    +z: List<&2, U32>, none: @+o: List<&2, U32> -> @+g: G.Gzip<z, o> -> Empty, +isb: {S.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}, +tout: U32, +k: U32, +fuel: Nat, +o: List<&2, U32>, st: Rr.Rs, +hv: {dec(fuel, z, tout, k) == (o, st) : List<&2, U32> & Rr.Rs}) -> {Sc.is_done(st) == False{} : Bool}:
  ok_st(st, e => none(o, sound(z, isb, okz, hz, tout, k, fuel, o, st, hv, e)))

# ... and a member whose stream is not DEFLATE is no gzip file: the spec
# fact the bug's file needs, from spec_member_unique's reasoning (a Member
# holds an Inflate). Stated here for the first member: no Inflate after the
# header means no Gzip.
def no_member_no_gzip(+z: List<&2, U32>, none: @+o: List<&2, U32> -> @+t: List<&2, U32> -> @+m: G.Member<z, o, t> -> Empty, +o: List<&2, U32>, +g: G.Gzip<z, o>) -> Empty:
  match g:
    case G.One{m}:
      none(o, [], m)
    case G.Many{o1, rest, m, o2, k, ho}:
      none(o1, rest, m)
