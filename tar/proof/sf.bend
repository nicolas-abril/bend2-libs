# tar x of any bytes, plain or gzip'd, is safe (TOTAL, SAFE): the run
# stops within its 2^32 requests, and every file it writes has a name
# Tar.name_ok takes (relative, not empty, no ".." component). The walk's
# fuel (the archive's block count, below 2^32) bounds the requests: each
# request of the walk spends one unit of it (ok), and a stopped run stays
# put (fu's XS). A file is written only at a QPut, and walk_put asks for
# one only when the cleaned name is safe (WP, NOK, CLg).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/tar2.bend as T2
import ../../byte-words/words.bend as Words
import ../../gzip-frame/gzip.bend as Gzip
import ../../crc32/crc32.bend as Crc32
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./fu.bend as Fu

# The invariant
# -------------

# a running walk state whose files are safe and which stops within p more
# requests (a walk of fuel f takes at most f + 1; tar x is not verbose)
def okl(st: Tar.St, +files: List<&2, Tar.Wf>, +p: Nat) -> Bool:
  match st:
    case Tar.SWalk{fuel, a, off, size, n, extract, verbose}:
      Bool.and(Bool.not(verbose), Bool.and(Wo.safe_all(files), Nat.is_lt(fuel, p)))
    case Tar.SXPut{fuel, off, size, n, extract, verbose}:
      Bool.and(Bool.not(verbose), Bool.and(Wo.safe_all(files), Nat.is_lt(fuel, p)))
    case Tar.SEnd{}:
      Bool.and(Wo.safe_all(files), Nat.is_lt(0n, p))
    case Tar.SDie{}:
      Bool.and(Wo.safe_all(files), Nat.is_lt(0n, p))
    case _:
      False{}

def okp(stop: Bool, st: Tar.St, +files: List<&2, Tar.Wf>, +p: Nat) -> Bool:
  match stop:
    case True{}:
      Wo.safe_all(files)
    case False{}:
      okl(st, files, p)

def ok(t: Tar.Xt, +p: Nat) -> Bool:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, files, stop}}:
      okp(stop, st, files, p)

# the files written so far, latest first
def xfiles(t: Tar.Xt) -> List<&2, Tar.Wf>:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, files, stop}}:
      files

# stopped, with safe files
def fin(t: Tar.Xt) -> Bool:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, files, stop}}:
      Bool.and(stop, Wo.safe_all(files))

# a state t reaches, with ok at p
def RES(t: Tar.Xt, +p: Nat) -> Type:
  Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {t == s : Tar.Xt}, _ => {ok(s, p) == True{} : Bool}>>

def amk(-p: Bool, -q: Bool, +hp: {p == True{} : Bool}, +hq: {q == True{} : Bool}) -> {Bool.and(p, q) == True{} : Bool}:
  %Equal.sym(Bool, p, True{}, hp) : {Bool.and(_, q) == True{} : Bool}
  hq

# Names
# -----

def CL0(s: String) -> {Tar.clean(s, False{}) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# a cleaned name has no leading '/'
def CLg(s: String, b: Bool, +e: {Ustar.head_is(s, 47) == b : Bool}) -> {Ustar.head_is(Tar.clean(s, b), 47) == False{} : Bool}:
  match s:
    case SNil{}:
      match b:
        case False{}:
          e
        case True{}:
          {==}
    case SCon{h, +t}:
      match b:
        case False{}:
          e
        case True{}:
          CLg(t, Ustar.head_is(t, 47), {==})

def NOK(+c: String, +hc: {Ustar.head_is(c, 47) == False{} : Bool}, +e: {Tar.unsafe(c) == False{} : Bool}) -> {Tar.name_ok(c) == True{} : Bool}:
  %Equal.sym(Bool, Ustar.head_is(c, 47), False{}, hc) : {Bool.and(Bool.not(_), Bool.not(Tar.unsafe(c))) == True{} : Bool}
  %Equal.sym(Bool, Tar.unsafe(c), False{}, e) : {Bool.and(Bool.not(False{}), Bool.not(_)) == True{} : Bool}
  {==}

# One request
# -----------

# a file put: its name is safe
def PUT(+q: Nat, +off: U32, +size: U32, +n: U32, +c: String, r: Tar.Rb, +files: List<&2, Tar.Wf>, -p: Nat, +hs: {Wo.safe_all(files) == True{} : Bool}, +hn: {Tar.name_ok(c) == True{} : Bool}, +hf: {Nat.is_lt(q, p) == True{} : Bool}) -> RES(Tar.Xt{Tar.SXPut{q, off, size, n, True{}, False{}}, Tar.xr_put(c, r, files)}, p):
  match r:
    case Tar.Rb{a, o}:
      (Tar.Xt{Tar.SXPut{q, off, size, n, True{}, False{}}, Tar.Xr{Tar.AArr{a}, Con{Tar.Wf{c, List.reverse(&2, U32, o)}, files}, False{}}}, ({==}, amk(Bool.and(Tar.name_ok(c), Wo.safe_all(files)), Nat.is_lt(q, p), amk(Tar.name_ok(c), Wo.safe_all(files), hn, hs), hf)))

# walk_put: a skip, or a put of the cleaned name c, safe as unsafe(c) is False
def WP(bad: Bool, +c: String, +e: {Tar.unsafe(c) == bad : Bool}, +q: Nat, a: Array<U32>, +raw: String, +size: U32, +off: U32, +n: U32, +files: List<&2, Tar.Wf>, -p: Nat, +hs: {Wo.safe_all(files) == True{} : Bool}, +hf: {Nat.is_lt(q, p) == True{} : Bool}, +hc: {Ustar.head_is(c, 47) == False{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_put(bad, False{}, q, a, c, raw, size, off, n), files), p):
  match bad:
    case True{}:
      (Tar.Xt{Tar.SWalk{q, a, off, size, n, True{}, False{}}, Tar.Xr{Tar.AGo{}, files, False{}}}, ({==}, amk(Wo.safe_all(files), Nat.is_lt(q, p), hs, hf)))
    case False{}:
      PUT(q, off, size, n, c, Tar.rb_go(U32.to_nat(size), Tar.Rb{a, []}, (off + 512 : U32)), files, p, hs, NOK(c, hc, e), hf)

def WE(ex: Bool, reg: Bool, +q: Nat, a: Array<U32>, +name: String, +size: U32, +off: U32, +n: U32, +files: List<&2, Tar.Wf>, -p: Nat, +hs: {Wo.safe_all(files) == True{} : Bool}, +hf: {Nat.is_lt(q, p) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_emit(ex, reg, False{}, q, a, name, size, off, n), files), p):
  match ex:
    case False{}:
      (Tar.Xt{Tar.SWalk{q, a, off, size, n, False{}, False{}}, Tar.Xr{Tar.AGo{}, files, False{}}}, ({==}, amk(Wo.safe_all(files), Nat.is_lt(q, p), hs, hf)))
    case True{}:
      match reg:
        case False{}:
          (Tar.Xt{Tar.SWalk{q, a, off, size, n, True{}, False{}}, Tar.Xr{Tar.AGo{}, files, False{}}}, ({==}, amk(Wo.safe_all(files), Nat.is_lt(q, p), hs, hf)))
        case True{}:
          WP(Tar.unsafe(Tar.clean(name, Ustar.head_is(name, 47))), Tar.clean(name, Ustar.head_is(name, 47)), {==}, q, a, name, size, off, n, files, p, hs, hf, CLg(name, Ustar.head_is(name, 47), {==}))

# walk_sum: a header whose checksum fails dies (its files so far safe), else walk_emit
def WS(bad: Bool, ex: Bool, reg: Bool, +q: Nat, a: Array<U32>, +name: String, +size: U32, +off: U32, +n: U32, +files: List<&2, Tar.Wf>, -p: Nat, +hs: {Wo.safe_all(files) == True{} : Bool}, +hf: {Nat.is_lt(q, p) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_sum(bad, ex, reg, False{}, q, a, name, size, off, n), files), p):
  match bad:
    case True{}:
      (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, hs))
    case False{}:
      WE(ex, reg, q, a, name, size, off, n, files, p, hs, hf)

# walk_next at fuel f <= p: a stop, or a running state of fuel f - 1
def WN(f: Nat, hd: Ustar.Hdr, +n: U32, +ex: Bool, +files: List<&2, Tar.Wf>, -p: Nat, +hs: {Wo.safe_all(files) == True{} : Bool}, +hf: {Nat.is_lt(f, 1n+p) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_next(f, hd, n, ex, False{}), files), p):
  match f:
    case 0n:
      (Tar.Xt{Tar.SEnd{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, hs))
    case 1n+q:
      match hd:
        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
          match end:
            case True{}:
              (Tar.Xt{Tar.SEnd{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, hs))
            case False{}:
              WS(U32.is_eq(kind, Ustar.bad_kind()), ex, U32.is_eq(kind, 48) || U32.is_eq(kind, 0), q, a, name, size, off, n, files, p, hs, hf)

# a stop: an end, or a death on an answer the walk did not ask for
def STOP(-st: Tar.St, -ans: Tar.Ans, +files: List<&2, Tar.Wf>, -p: Nat, +hs: {Wo.safe_all(files) == True{} : Bool}) -> {ok(Tar.Xt{st, Tar.Xr{ans, files, True{}}}, p) == True{} : Bool}:
  hs

# the step from a running state that is ok at 1 + p reaches one ok at p
def STEP(+p: Nat, st: Tar.St, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +h: {okl(st, files, 1n+p) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.step(st, ans), files), p):
  match st:
    case Tar.SWalk{+f, a, +off, +size, +n, +ex, v}:
      match v:
        case True{}:
          Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SWalk{f, a, off, size, n, ex, True{}}, ans), files), p), h)
        case False{}:
          match ans:
            case Tar.AGo{}:
              WN(f, Ustar.header_at_x(a, Tar.next_off(off, size), n), n, ex, files, p, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h), Arr.BP.and.r(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h))
            case Tar.AArgs{args}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.AEnv{r}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.ANum{k}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.AData{r}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.AArr{b}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
    case Tar.SXPut{+f, +off, +size, +n, +ex, v}:
      match v:
        case True{}:
          Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SXPut{f, off, size, n, ex, True{}}, ans), files), p), h)
        case False{}:
          match ans:
            case Tar.AArr{a}:
              WN(f, Ustar.header_at_x(a, Tar.next_off(off, size), n), n, ex, files, p, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h), Arr.BP.and.r(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h))
            case Tar.AGo{}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.AArgs{args}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.AEnv{r}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.ANum{k}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
            case Tar.AData{r}:
              (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(f, 1n+p), h)))
    case Tar.SEnd{}:
      (Tar.Xt{Tar.SEnd{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), True{}, h)))
    case Tar.SDie{}:
      (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}}, ({==}, Arr.BP.and.l(Wo.safe_all(files), True{}, h)))
    case Tar.SArgs{}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SArgs{}, ans), files), p), h)
    case Tar.SEnv{}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SEnv{}, ans), files), p), h)
    case Tar.SThreads{a, b, c, d, e}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SThreads{a, b, c, d, e}, ans), files), p), h)
    case Tar.SMan{a, b, c, d}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SMan{a, b, c, d}, ans), files), p), h)
    case Tar.SManSay{a, b, c}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SManSay{a, b, c}, ans), files), p), h)
    case Tar.SCreated{a, b}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SCreated{a, b}, ans), files), p), h)
    case Tar.SHead{a, b}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SHead{a, b}, ans), files), p), h)
    case Tar.SFillW{a, b, c, d, e, g, i, j, k}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SFillW{a, b, c, d, e, g, i, j, k}, ans), files), p), h)
    case Tar.SPlainW{a, b, c}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SPlainW{a, b, c}, ans), files), p), h)
    case Tar.SParts{a, b, c}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SParts{a, b, c}, ans), files), p), h)
    case Tar.SXRead{a, b, c}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SXRead{a, b, c}, ans), files), p), h)
    case Tar.SXSay{a, b, c, d, e, g, i, j}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SXSay{a, b, c, d, e, g, i, j}, ans), files), p), h)
    case Tar.SLSize{a}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SLSize{a}, ans), files), p), h)
    case Tar.SLFirst{a, b, c}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SLFirst{a, b, c}, ans), files), p), h)
    case Tar.SLNext{a, b, c, d}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SLNext{a, b, c, d}, ans), files), p), h)
    case Tar.SLHdr{a, b, c, d, e}:
      Arr.C1.Bool.clash.ft(RES(Tar.xt_turn(Tar.step(Tar.SLHdr{a, b, c, d, e}, ans), files), p), h)

# no running state is ok at 0
def Z(st: Tar.St, +files: List<&2, Tar.Wf>, +h: {okl(st, files, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match st:
    case Tar.SWalk{+f, a, off, size, n, ex, v}:
      Equal.trans(Bool, False{}, Nat.is_lt(f, 0n), True{}, Equal.sym(Bool, Nat.is_lt(f, 0n), False{}, Arr.V.Lt.no0(f)), Arr.BP.and.r(Wo.safe_all(files), Nat.is_lt(f, 0n), Arr.BP.and.r(Bool.not(v), Bool.and(Wo.safe_all(files), Nat.is_lt(f, 0n)), h)))
    case Tar.SXPut{+f, off, size, n, ex, v}:
      Equal.trans(Bool, False{}, Nat.is_lt(f, 0n), True{}, Equal.sym(Bool, Nat.is_lt(f, 0n), False{}, Arr.V.Lt.no0(f)), Arr.BP.and.r(Wo.safe_all(files), Nat.is_lt(f, 0n), Arr.BP.and.r(Bool.not(v), Bool.and(Wo.safe_all(files), Nat.is_lt(f, 0n)), h)))
    case Tar.SEnd{}:
      Arr.BP.and.r(Wo.safe_all(files), False{}, h)
    case Tar.SDie{}:
      Arr.BP.and.r(Wo.safe_all(files), False{}, h)
    case Tar.SArgs{}:
      h
    case Tar.SEnv{}:
      h
    case Tar.SThreads{a, b, c, d, e}:
      h
    case Tar.SMan{a, b, c, d}:
      h
    case Tar.SManSay{a, b, c}:
      h
    case Tar.SCreated{a, b}:
      h
    case Tar.SHead{a, b}:
      h
    case Tar.SFillW{a, b, c, d, e, g, i, j, k}:
      h
    case Tar.SPlainW{a, b, c}:
      h
    case Tar.SParts{a, b, c}:
      h
    case Tar.SXRead{a, b, c}:
      h
    case Tar.SXSay{a, b, c, d, e, g, i, j}:
      h
    case Tar.SLSize{a}:
      h
    case Tar.SLFirst{a, b, c}:
      h
    case Tar.SLNext{a, b, c, d}:
      h
    case Tar.SLHdr{a, b, c, d, e}:
      h

# The run
# -------

# the rest of the run from the state a step reaches
def CONT(-p: Nat, -T: Tar.Xt, r: RES(T, p), k: @x: Tar.Xt -> @hx: {ok(x, p) == True{} : Bool} -> {fin(Fu.xst(p, x)) == True{} : Bool}) -> {fin(Fu.xst(p, T)) == True{} : Bool}:
  match r:
    case (s, q):
      match q:
        case (e, hk):
          %Equal.sym(Tar.Xt, T, s, e) : {fin(Fu.xst(p, _)) == True{} : Bool}
          k(s, hk)

# n single steps from a state ok at n end stopped, with safe files
def IND(+n: Nat, t: Tar.Xt, +h: {ok(t, n) == True{} : Bool}) -> {fin(Fu.xst(n, t)) == True{} : Bool}:
  match n:
    case 0n:
      match t:
        case Tar.Xt{st, Tar.Xr{ans, files, True{}}}:
          %Equal.sym(Tar.Xt, Fu.xst(0n, Tar.Xt{st, Tar.Xr{ans, files, True{}}}), Tar.Xt{st, Tar.Xr{ans, files, True{}}}, Fu.XS(0n, st, ans, files)) : {fin(_) == True{} : Bool}
          h
        case Tar.Xt{st, Tar.Xr{ans, +files, False{}}}:
          Arr.C1.Bool.clash.ft({fin(Fu.xst(0n, Tar.Xt{st, Tar.Xr{ans, files, False{}}})) == True{} : Bool}, Z(st, files, h))
    case 1n+(+p):
      match t:
        case Tar.Xt{st, Tar.Xr{ans, files, True{}}}:
          %Equal.sym(Tar.Xt, Fu.xst(1n+p, Tar.Xt{st, Tar.Xr{ans, files, True{}}}), Tar.Xt{st, Tar.Xr{ans, files, True{}}}, Fu.XS(1n+p, st, ans, files)) : {fin(_) == True{} : Bool}
          h
        case Tar.Xt{st, Tar.Xr{ans, +files, False{}}}:
          CONT(p, Tar.xt_turn(Tar.step(st, ans), files), STEP(p, st, ans, files, h), x => hx => IND(p, x, hx))

def UB(+u: U32) -> {Nat.is_lt(U32.to_nat(u), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  T2.u.val(u)

def UB1(+u: U32) -> {Nat.is_lt(U32.to_nat(u), 1n+Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.V.Lt.succ(U32.to_nat(u), Arr.C4.Nat.up(32n, 1n), UB(u))

# the first request: the walk of the (decoded) archive, at its block count
# (below 1 + P for every U32, hP)
def WST(r: Array<U32> & U32, -P: Nat, hP: @u: U32 -> {Nat.is_lt(U32.to_nat(u), 1n+P) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_start(r, True{}, False{}), []), P):
  match r:
    case (a, +n):
      WN(U32.to_nat((n / 512 + 1 : U32)), Ustar.header_at_x(a, 0, n), n, True{}, [], P, {==}, hP((n / 512 + 1 : U32)))

# gzip'd input is checked whole before the walk: a mismatch dies, having
# written nothing
def WOK(cok: Bool, lok: Bool, a: Array<U32>, +m: U32, -P: Nat, hP: @u: U32 -> {Nat.is_lt(U32.to_nat(u), 1n+P) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_ok(cok, lok, a, m, True{}, False{}), []), P):
  match cok:
    case False{}:
      (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, [], True{}}}, ({==}, {==}))
    case True{}:
      match lok:
        case False{}:
          (Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, [], True{}}}, ({==}, {==}))
        case True{}:
          WST((a, m), P, hP)

def CRC(r: Array<U32> & U32, +m: U32, +crc: U32, +isize: U32, -P: Nat, hP: @u: U32 -> {Nat.is_lt(U32.to_nat(u), 1n+P) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_crc(r, m, crc, isize, True{}, False{}), []), P):
  match r:
    case (a, +c):
      WOK(U32.is_eq(c, crc), U32.is_eq(m, isize), a, m, P, hP)

def CHK(d: Gzip.Dc, -P: Nat, hP: @u: U32 -> {Nat.is_lt(U32.to_nat(u), 1n+P) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_check(d, True{}, False{}), []), P):
  match d:
    case Gzip.Dc{a, +m, +crc, +isize}:
      CRC(Crc32.fast(a, 0, m, 0), m, crc, isize, P, hP)

def GZ(z: Bool, a: Array<U32>, +n: U32, -P: Nat, hP: @u: U32 -> {Nat.is_lt(U32.to_nat(u), 1n+P) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_gz(z, a, n, True{}, False{}), []), P):
  match z:
    case True{}:
      CHK(Gzip.decode_checked(a, n), P, hP)
    case False{}:
      WST((a, n), P, hP)

def PEEK(r: Array<U32> & Bool, +n: U32, gz: Bool, -P: Nat, hP: @u: U32 -> {Nat.is_lt(U32.to_nat(u), 1n+P) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.walk_peek(r, n, gz, True{}, False{}), []), P):
  match r:
    case (a, m):
      GZ(gz || m, a, n, P, hP)

def STA(r: Array<U32> & U32, gz: Bool, -P: Nat, hP: @u: U32 -> {Nat.is_lt(U32.to_nat(u), 1n+P) == True{} : Bool}) -> RES(Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{r}), []), P):
  match r:
    case (a, +n):
      PEEK(Gzip.is_gzip(a), n, gz, P, hP)

# 2^32 requests (xt_run at depth 32, fu's XRE) from a state ok at 2^32
def RUN(t: Tar.Xt, r: RES(t, Arr.C4.Nat.up(32n, 1n))) -> {fin(Tar.xt_run(32n, t)) == True{} : Bool}:
  %Equal.sym(Tar.Xt, Tar.xt_run(32n, t), Fu.xst(Arr.C4.Nat.up(32n, 1n), t), Fu.XRE(32n, t, Fu.XR(32n, t))) : {fin(_) == True{} : Bool}
  CONT(Arr.C4.Nat.up(32n, 1n), t, r, x => hx => IND(Arr.C4.Nat.up(32n, 1n), x, hx))

# tar x of any bytes ends stopped, with safe files
def FIN(+bytes: List<&2, U32>, +gz: Bool) -> {fin(Tar.extract_run(bytes, gz)) == True{} : Bool}:
  RUN(Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(bytes, Array.new(U32, Words.depth_for(((Tar.llen(bytes, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(bytes, 0))}), []),
    STA((Tar.wb_go(bytes, Array.new(U32, Words.depth_for(((Tar.llen(bytes, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(bytes, 0)), gz, Arr.C4.Nat.up(32n, 1n), u => UB1(u)))

# reversing keeps the names safe
def SRG(xs: List<&2, Tar.Wf>, +acc: List<&2, Tar.Wf>, +h1: {Wo.safe_all(xs) == True{} : Bool}, +h2: {Wo.safe_all(acc) == True{} : Bool}) -> {Wo.safe_all(List.reverse.go(&2, Tar.Wf, xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{Tar.Wf{+nm, +b}, +t}:
      SRG(t, Con{Tar.Wf{nm, b}, acc}, Arr.BP.and.r(Tar.name_ok(nm), Wo.safe_all(t), h1), amk(Tar.name_ok(nm), Wo.safe_all(acc), Arr.BP.and.l(Tar.name_ok(nm), Wo.safe_all(t), h1), h2))

def FD(t: Tar.Xt, +h: {fin(t) == True{} : Bool}) -> {Tar.xt_done(t) == True{} : Bool}:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, +files, stop}}:
      Arr.BP.and.l(stop, Wo.safe_all(files), h)

def FS(t: Tar.Xt, +h: {fin(t) == True{} : Bool}) -> {Wo.safe_all(Tar.xt_out(t)) == True{} : Bool}:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, +files, stop}}:
      SRG(files, [], Arr.BP.and.r(stop, Wo.safe_all(files), h), {==})

# Exported
# --------

# tar x of any bytes stops within its 2^32 requests
def TOTAL(+bytes: List<&2, U32>, +gz: Bool) -> {Tar.extract_done(bytes, gz) == True{} : Bool}:
  FD(Tar.extract_run(bytes, gz), FIN(bytes, gz))

# and every file it writes has a safe name
def SAFE(+bytes: List<&2, U32>, +gz: Bool) -> {Wo.safe_all(Tar.run_extract(bytes, gz)) == True{} : Bool}:
  FS(Tar.extract_run(bytes, gz), FIN(bytes, gz))
