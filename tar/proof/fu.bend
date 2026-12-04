# tar's runs at depth d are their one-step loops at fuel 2^d: wc_run and
# xt_run (depth 1 + p is depth p twice) take the same steps as 2^d single
# steps (WRE, XRE), and wc_go and xt_go at fuel n are n single steps (WG,
# XG). Every lemma here is generic in the depth, the fuel and the state, so
# no conversion runs the machine or expands 2^32.
import Base
import ../../deflate/proof/array.bend as Arr
import ../core.bend as Tar

def DB(+x: Nat) -> {Nat.add(x, x) == Nat.double(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      Equal.trans(Nat, Nat.add(1n+y, 1n+y), 2n+Nat.add(y, y), 2n+Nat.double(y), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(y, 1n+y), 1n+Nat.add(y, y), Arr.C4.Nat.add_succ(y, y)), Equal.cong(Nat, Nat, z => 2n+z, Nat.add(y, y), Nat.double(y), DB(y)))

# tar c
# -----

# n single steps
def wst(+n: Nat, t: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32) -> Tar.Wt:
  match n:
    case 0n:
      t
    case 1n+p:
      wst(p, Tar.wc_run(0n, t, W, th), W, th)

# a stopped run stays put
def WS(+n: Nat, -st: Tar.St, -ans: Tar.Ans, -out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32) -> {wst(n, Tar.Wt{st, Tar.Wr{ans, out, True{}}}, W, th) == Tar.Wt{st, Tar.Wr{ans, out, True{}}} : Tar.Wt}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      WS(p, st, ans, out, W, th)

# n steps, then m
def WA(+n: Nat, +m: Nat, -t: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32) -> {wst(Nat.add(n, m), t, W, th) == wst(m, wst(n, t, W, th), W, th) : Tar.Wt}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      WA(p, m, Tar.wc_run(0n, t, W, th), W, th)

# depth d takes the same steps as 2^d single steps, to some state s; the
# state is handed back, so the second half of a doubling starts from it
def wr.c(+p: Nat, -T: Tar.Wt, -s1: Tar.Wt, s2: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32, e1: {Tar.wc_run(p, T, W, th) == s1 : Tar.Wt}, f1: {wst(Arr.C4.Nat.up(p, 1n), T, W, th) == s1 : Tar.Wt}, r2: Sigma<&1, &1, {Tar.wc_run(p, s1, W, th) == s2 : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(p, 1n), s1, W, th) == s2 : Tar.Wt}>) -> Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(p, Tar.wc_run(p, T, W, th), W, th) == s : Tar.Wt}, _ => {wst(Nat.double(Arr.C4.Nat.up(p, 1n)), T, W, th) == s : Tar.Wt}>>:
  match r2:
    case (e2, f2):
      (s2, (Equal.trans(Tar.Wt, Tar.wc_run(p, Tar.wc_run(p, T, W, th), W, th), Tar.wc_run(p, s1, W, th), s2, Equal.cong(Tar.Wt, Tar.Wt, z => Tar.wc_run(p, z, W, th), Tar.wc_run(p, T, W, th), s1, e1), e2),
        Equal.trans(Tar.Wt, wst(Nat.double(Arr.C4.Nat.up(p, 1n)), T, W, th), wst(Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), T, W, th), s2, Equal.cong(Nat, Tar.Wt, n => wst(n, T, W, th), Nat.double(Arr.C4.Nat.up(p, 1n)), Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), Equal.sym(Nat, Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), Nat.double(Arr.C4.Nat.up(p, 1n)), DB(Arr.C4.Nat.up(p, 1n)))),
      Equal.trans(Tar.Wt, wst(Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), T, W, th), wst(Arr.C4.Nat.up(p, 1n), wst(Arr.C4.Nat.up(p, 1n), T, W, th), W, th), s2, WA(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n), T, W, th),
        Equal.trans(Tar.Wt, wst(Arr.C4.Nat.up(p, 1n), wst(Arr.C4.Nat.up(p, 1n), T, W, th), W, th), wst(Arr.C4.Nat.up(p, 1n), s1, W, th), s2, Equal.cong(Tar.Wt, Tar.Wt, z => wst(Arr.C4.Nat.up(p, 1n), z, W, th), wst(Arr.C4.Nat.up(p, 1n), T, W, th), s1, f1), f2)))))

def wr.b(+p: Nat, -T: Tar.Wt, -s1: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32, r1: Sigma<&1, &1, {Tar.wc_run(p, T, W, th) == s1 : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(p, 1n), T, W, th) == s1 : Tar.Wt}>, r2: Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(p, s1, W, th) == s : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(p, 1n), s1, W, th) == s : Tar.Wt}>>) -> Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(p, Tar.wc_run(p, T, W, th), W, th) == s : Tar.Wt}, _ => {wst(Nat.double(Arr.C4.Nat.up(p, 1n)), T, W, th) == s : Tar.Wt}>>:
  match r1:
    case (e1, f1):
      match r2:
        case (s2, q2):
          wr.c(p, T, s1, s2, W, th, e1, f1, q2)

def wr.a(+p: Nat, -T: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32, r: Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(p, T, W, th) == s : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(p, 1n), T, W, th) == s : Tar.Wt}>>, k: @x: Tar.Wt -> Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(p, x, W, th) == s : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(p, 1n), x, W, th) == s : Tar.Wt}>>) -> Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(p, Tar.wc_run(p, T, W, th), W, th) == s : Tar.Wt}, _ => {wst(Nat.double(Arr.C4.Nat.up(p, 1n)), T, W, th) == s : Tar.Wt}>>:
  match r:
    case (s1, q1):
      wr.b(p, T, s1, W, th, q1, k(s1))

def WR(+d: Nat, t: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32) -> Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(d, t, W, th) == s : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(d, 1n), t, W, th) == s : Tar.Wt}>>:
  match d, t:
    case 0n, Tar.Wt{st, Tar.Wr{ans, out, True{}}}:
      (Tar.Wt{st, Tar.Wr{ans, out, True{}}}, ({==}, {==}))
    case 0n, Tar.Wt{st, Tar.Wr{ans, out, False{}}}:
      (Tar.wc_turn(Tar.step(st, ans), out, W, th), ({==}, {==}))
    case 1n+(+p), Tar.Wt{st, Tar.Wr{ans, out, True{}}}:
      (Tar.Wt{st, Tar.Wr{ans, out, True{}}}, ({==}, WS(Nat.double(Arr.C4.Nat.up(p, 1n)), st, ans, out, W, th)))
    case 1n+(+p), Tar.Wt{st, Tar.Wr{ans, out, False{}}}:
      wr.a(p, Tar.Wt{st, Tar.Wr{ans, out, False{}}}, W, th, WR(p, Tar.Wt{st, Tar.Wr{ans, out, False{}}}, W, th), x => WR(p, x, W, th))

def wre.b(+d: Nat, -t: Tar.Wt, -s: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32, q: Sigma<&1, &1, {Tar.wc_run(d, t, W, th) == s : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(d, 1n), t, W, th) == s : Tar.Wt}>) -> {Tar.wc_run(d, t, W, th) == wst(Arr.C4.Nat.up(d, 1n), t, W, th) : Tar.Wt}:
  match q:
    case (e, f):
      Equal.trans(Tar.Wt, Tar.wc_run(d, t, W, th), s, wst(Arr.C4.Nat.up(d, 1n), t, W, th), e, Equal.sym(Tar.Wt, wst(Arr.C4.Nat.up(d, 1n), t, W, th), s, f))

# so the run at depth d is the 2^d single steps
def WRE(+d: Nat, -t: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32, r: Sigma<&1, &1, Tar.Wt, s => Sigma<&1, &1, {Tar.wc_run(d, t, W, th) == s : Tar.Wt}, _ => {wst(Arr.C4.Nat.up(d, 1n), t, W, th) == s : Tar.Wt}>>) -> {Tar.wc_run(d, t, W, th) == wst(Arr.C4.Nat.up(d, 1n), t, W, th) : Tar.Wt}:
  match r:
    case (s, q):
      wre.b(d, t, s, W, th, q)

# the loop at fuel n is n single steps, then the archive
def WG(+n: Nat, t: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32) -> {Tar.wc_go(n, t, W, th) == Tar.wc_out(wst(n, t, W, th)) : List<&2, U32>}:
  match n, t:
    case 0n, Tar.Wt{st, Tar.Wr{ans, out, True{}}}:
      {==}
    case 0n, Tar.Wt{st, Tar.Wr{ans, out, False{}}}:
      {==}
    case 1n+p, Tar.Wt{st, Tar.Wr{ans, out, True{}}}:
      Equal.cong(Tar.Wt, List<&2, U32>, z => Tar.wc_out(z), Tar.Wt{st, Tar.Wr{ans, out, True{}}}, wst(p, Tar.Wt{st, Tar.Wr{ans, out, True{}}}, W, th), Equal.sym(Tar.Wt, wst(p, Tar.Wt{st, Tar.Wr{ans, out, True{}}}, W, th), Tar.Wt{st, Tar.Wr{ans, out, True{}}}, WS(p, st, ans, out, W, th)))
    case 1n+p, Tar.Wt{st, Tar.Wr{ans, out, False{}}}:
      WG(p, Tar.wc_turn(Tar.step(st, ans), out, W, th), W, th)


# tar x
# -----

# n single steps
def xst(+n: Nat, t: Tar.Xt) -> Tar.Xt:
  match n:
    case 0n:
      t
    case 1n+p:
      xst(p, Tar.xt_run(0n, t))

# a stopped run stays put
def XS(+n: Nat, -st: Tar.St, -ans: Tar.Ans, -out: List<&2, Tar.Wf>) -> {xst(n, Tar.Xt{st, Tar.Xr{ans, out, True{}}}) == Tar.Xt{st, Tar.Xr{ans, out, True{}}} : Tar.Xt}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      XS(p, st, ans, out)

# n steps, then m
def XA(+n: Nat, +m: Nat, -t: Tar.Xt) -> {xst(Nat.add(n, m), t) == xst(m, xst(n, t)) : Tar.Xt}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      XA(p, m, Tar.xt_run(0n, t))

# depth d takes the same steps as 2^d single steps, to some state s; the
# state is handed back, so the second half of a doubling starts from it
def xr.c(+p: Nat, -T: Tar.Xt, -s1: Tar.Xt, s2: Tar.Xt, e1: {Tar.xt_run(p, T) == s1 : Tar.Xt}, f1: {xst(Arr.C4.Nat.up(p, 1n), T) == s1 : Tar.Xt}, r2: Sigma<&1, &1, {Tar.xt_run(p, s1) == s2 : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(p, 1n), s1) == s2 : Tar.Xt}>) -> Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(p, Tar.xt_run(p, T)) == s : Tar.Xt}, _ => {xst(Nat.double(Arr.C4.Nat.up(p, 1n)), T) == s : Tar.Xt}>>:
  match r2:
    case (e2, f2):
      (s2, (Equal.trans(Tar.Xt, Tar.xt_run(p, Tar.xt_run(p, T)), Tar.xt_run(p, s1), s2, Equal.cong(Tar.Xt, Tar.Xt, z => Tar.xt_run(p, z), Tar.xt_run(p, T), s1, e1), e2),
        Equal.trans(Tar.Xt, xst(Nat.double(Arr.C4.Nat.up(p, 1n)), T), xst(Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), T), s2, Equal.cong(Nat, Tar.Xt, n => xst(n, T), Nat.double(Arr.C4.Nat.up(p, 1n)), Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), Equal.sym(Nat, Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), Nat.double(Arr.C4.Nat.up(p, 1n)), DB(Arr.C4.Nat.up(p, 1n)))),
      Equal.trans(Tar.Xt, xst(Nat.add(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n)), T), xst(Arr.C4.Nat.up(p, 1n), xst(Arr.C4.Nat.up(p, 1n), T)), s2, XA(Arr.C4.Nat.up(p, 1n), Arr.C4.Nat.up(p, 1n), T),
        Equal.trans(Tar.Xt, xst(Arr.C4.Nat.up(p, 1n), xst(Arr.C4.Nat.up(p, 1n), T)), xst(Arr.C4.Nat.up(p, 1n), s1), s2, Equal.cong(Tar.Xt, Tar.Xt, z => xst(Arr.C4.Nat.up(p, 1n), z), xst(Arr.C4.Nat.up(p, 1n), T), s1, f1), f2)))))

def xr.b(+p: Nat, -T: Tar.Xt, -s1: Tar.Xt, r1: Sigma<&1, &1, {Tar.xt_run(p, T) == s1 : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(p, 1n), T) == s1 : Tar.Xt}>, r2: Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(p, s1) == s : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(p, 1n), s1) == s : Tar.Xt}>>) -> Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(p, Tar.xt_run(p, T)) == s : Tar.Xt}, _ => {xst(Nat.double(Arr.C4.Nat.up(p, 1n)), T) == s : Tar.Xt}>>:
  match r1:
    case (e1, f1):
      match r2:
        case (s2, q2):
          xr.c(p, T, s1, s2, e1, f1, q2)

def xr.a(+p: Nat, -T: Tar.Xt, r: Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(p, T) == s : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(p, 1n), T) == s : Tar.Xt}>>, k: @x: Tar.Xt -> Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(p, x) == s : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(p, 1n), x) == s : Tar.Xt}>>) -> Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(p, Tar.xt_run(p, T)) == s : Tar.Xt}, _ => {xst(Nat.double(Arr.C4.Nat.up(p, 1n)), T) == s : Tar.Xt}>>:
  match r:
    case (s1, q1):
      xr.b(p, T, s1, q1, k(s1))

def XR(+d: Nat, t: Tar.Xt) -> Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(d, t) == s : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(d, 1n), t) == s : Tar.Xt}>>:
  match d, t:
    case 0n, Tar.Xt{st, Tar.Xr{ans, out, True{}}}:
      (Tar.Xt{st, Tar.Xr{ans, out, True{}}}, ({==}, {==}))
    case 0n, Tar.Xt{st, Tar.Xr{ans, out, False{}}}:
      (Tar.xt_turn(Tar.step(st, ans), out), ({==}, {==}))
    case 1n+(+p), Tar.Xt{st, Tar.Xr{ans, out, True{}}}:
      (Tar.Xt{st, Tar.Xr{ans, out, True{}}}, ({==}, XS(Nat.double(Arr.C4.Nat.up(p, 1n)), st, ans, out)))
    case 1n+(+p), Tar.Xt{st, Tar.Xr{ans, out, False{}}}:
      xr.a(p, Tar.Xt{st, Tar.Xr{ans, out, False{}}}, XR(p, Tar.Xt{st, Tar.Xr{ans, out, False{}}}), x => XR(p, x))

def xre.b(+d: Nat, -t: Tar.Xt, -s: Tar.Xt, q: Sigma<&1, &1, {Tar.xt_run(d, t) == s : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(d, 1n), t) == s : Tar.Xt}>) -> {Tar.xt_run(d, t) == xst(Arr.C4.Nat.up(d, 1n), t) : Tar.Xt}:
  match q:
    case (e, f):
      Equal.trans(Tar.Xt, Tar.xt_run(d, t), s, xst(Arr.C4.Nat.up(d, 1n), t), e, Equal.sym(Tar.Xt, xst(Arr.C4.Nat.up(d, 1n), t), s, f))

# so the run at depth d is the 2^d single steps
def XRE(+d: Nat, -t: Tar.Xt, r: Sigma<&1, &1, Tar.Xt, s => Sigma<&1, &1, {Tar.xt_run(d, t) == s : Tar.Xt}, _ => {xst(Arr.C4.Nat.up(d, 1n), t) == s : Tar.Xt}>>) -> {Tar.xt_run(d, t) == xst(Arr.C4.Nat.up(d, 1n), t) : Tar.Xt}:
  match r:
    case (s, q):
      xre.b(d, t, s, q)

# the loop at fuel n is n single steps, then the files
def XG(+n: Nat, t: Tar.Xt) -> {Tar.xt_go(n, t) == Tar.xt_out(xst(n, t)) : List<&2, Tar.Wf>}:
  match n, t:
    case 0n, Tar.Xt{st, Tar.Xr{ans, out, True{}}}:
      {==}
    case 0n, Tar.Xt{st, Tar.Xr{ans, out, False{}}}:
      {==}
    case 1n+p, Tar.Xt{st, Tar.Xr{ans, out, True{}}}:
      Equal.cong(Tar.Xt, List<&2, Tar.Wf>, z => Tar.xt_out(z), Tar.Xt{st, Tar.Xr{ans, out, True{}}}, xst(p, Tar.Xt{st, Tar.Xr{ans, out, True{}}}), Equal.sym(Tar.Xt, xst(p, Tar.Xt{st, Tar.Xr{ans, out, True{}}}), Tar.Xt{st, Tar.Xr{ans, out, True{}}}, XS(p, st, ans, out)))
    case 1n+p, Tar.Xt{st, Tar.Xr{ans, out, False{}}}:
      XG(p, Tar.xt_turn(Tar.step(st, ans), out))

