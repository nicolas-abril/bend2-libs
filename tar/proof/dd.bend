# Whether tar c died: a run that fails its check dies at any fuel (DIED);
# a dead run wrote nothing (EMPTY); a run whose output is not empty did
# not die (KN). wd is wc_go's twin that reports death instead of output.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../../byte-words/words.bend as Words
import ../../gzip-frame/gzip.bend as Gz
import ./fm.bend as M
import ./cm.bend as CM
import ./fu.bend as FU

def wd(fuel: Nat, t: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32) -> Bool:
  match fuel, t:
    case 0n, Tar.Wt{st, Tar.Wr{ans, out, stop}}:
      Bool.not(Tar.ended(stop, st))
    case 1n+p, Tar.Wt{st, Tar.Wr{ans, out, True{}}}:
      Bool.not(Tar.ended(True{}, st))
    case 1n+p, Tar.Wt{st, Tar.Wr{ans, out, False{}}}:
      wd(p, Tar.wc_turn(Tar.step(st, ans), out, W, th), W, th)

# n single steps, then whether the run died
def WD(+n: Nat, t: Tar.Wt, +W: List<&2, Tar.Wf>, +th: U32) -> {wd(n, t, W, th) == Tar.wc_died(FU.wst(n, t, W, th)) : Bool}:
  match n, t:
    case 0n, Tar.Wt{st, Tar.Wr{ans, out, True{}}}:
      {==}
    case 0n, Tar.Wt{st, Tar.Wr{ans, out, False{}}}:
      {==}
    case 1n+p, Tar.Wt{st, Tar.Wr{ans, out, True{}}}:
      Equal.cong(Tar.Wt, Bool, z => Tar.wc_died(z), Tar.Wt{st, Tar.Wr{ans, out, True{}}}, FU.wst(p, Tar.Wt{st, Tar.Wr{ans, out, True{}}}, W, th), Equal.sym(Tar.Wt, FU.wst(p, Tar.Wt{st, Tar.Wr{ans, out, True{}}}, W, th), Tar.Wt{st, Tar.Wr{ans, out, True{}}}, FU.WS(p, st, ans, out, W, th)))
    case 1n+p, Tar.Wt{st, Tar.Wr{ans, out, False{}}}:
      WD(p, Tar.wc_turn(Tar.step(st, ans), out, W, th), W, th)

# a dead run stays dead
def DIE0(+p: Nat, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +msg: String) -> {wd(p, Tar.wc_turn(Tar.die(msg), out, W, th), W, th) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

# the manifest checked and failed
def ENDd(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +p: Nat, +hno: {CM.ckok(A, [], [], 0, True{}) == False{} : Bool})
    -> {wd(p, Tar.wc_turn(Tar.man_next([], M.tup(A), CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}:
  %Equal.sym(Tar.Ck, Tar.ck_go(M.tup(A), [], [], 0, True{}), Tar.Ck{CM.ckok(A, [], [], 0, True{}), M.tup(List.reverse.go(&2, M.TmD, A, []))}, CM.CKL(A, [], [], 0, True{})) : {wd(p, Tar.wc_turn(Tar.man_end(_, CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}
  %Equal.sym(Bool, CM.ckok(A, [], [], 0, True{}), False{}, hno) : {wd(p, Tar.wc_turn(Tar.man_go(_, M.tup(List.reverse.go(&2, M.TmD, A, [])), CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}
  DIE0(p, out, W, th, Tar.why(M.tup(List.reverse.go(&2, M.TmD, A, []))))

# cut short while asking for a size
def M0d(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +h: String, t: List<&2, String>, acc: List<&1, Ustar.Tm>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +hf: {Tar.found(W, h) == True{} : Bool})
    -> {wd(0n, Tar.wc_turn(Tar.man_next(Con{h, t}, acc, CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}:
  %Equal.sym(Bool, Tar.found(W, h), True{}, hf) : {wd(0n, Tar.Wt{Tar.SMan{h, t, acc, CM.cfg(vb, ot, gz, level, dep, pay)}, Tar.wc_size(_, Tar.fsize(Tar.look(W, h)), out)}, W, th) == True{} : Bool}
  {==}

def M1d(+ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +h: String, t: List<&2, String>, acc: List<&1, Ustar.Tm>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +hf: {Tar.found(W, h) == True{} : Bool})
    -> {wd(1n, Tar.wc_turn(Tar.man_next(Con{h, t}, acc, CM.cfg(True{}, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}:
  %Equal.sym(Bool, Tar.found(W, h), True{}, hf) : {wd(1n, Tar.Wt{Tar.SMan{h, t, acc, CM.cfg(True{}, ot, gz, level, dep, pay)}, Tar.wc_size(_, Tar.fsize(Tar.look(W, h)), out)}, W, th) == True{} : Bool}
  {==}

def MAN1d(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +h: String, t: List<&2, String>, acc: List<&1, Ustar.Tm>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, p: Nat, +hf: {Tar.found(W, h) == True{} : Bool})
    -> {wd(CM.mc(vb, p), Tar.wc_turn(Tar.man_next(Con{h, t}, acc, CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th) == wd(p, Tar.wc_turn(Tar.man_next(t, Con{Ustar.Tm{h, CM.sz(W, h)}, acc}, CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th) : Bool}:
  match vb:
    case True{}:
    %Equal.sym(Bool, Tar.found(W, h), True{}, hf) : {wd(2n+p, Tar.Wt{Tar.SMan{h, t, acc, CM.cfg(True{}, ot, gz, level, dep, pay)}, Tar.wc_size(_, Tar.fsize(Tar.look(W, h)), out)}, W, th) == wd(p, Tar.wc_turn(Tar.man_next(t, Con{Ustar.Tm{h, CM.sz(W, h)}, acc}, CM.cfg(True{}, ot, gz, level, dep, pay)), out, W, th), W, th) : Bool}
      {==}
    case False{}:
    %Equal.sym(Bool, Tar.found(W, h), True{}, hf) : {wd(1n+p, Tar.Wt{Tar.SMan{h, t, acc, CM.cfg(False{}, ot, gz, level, dep, pay)}, Tar.wc_size(_, Tar.fsize(Tar.look(W, h)), out)}, W, th) == wd(p, Tar.wc_turn(Tar.man_next(t, Con{Ustar.Tm{h, CM.sz(W, h)}, acc}, CM.cfg(False{}, ot, gz, level, dep, pay)), out, W, th), W, th) : Bool}
      {==}

# the manifest's run, failing its check, dies at any fuel F
def MANd.T(+ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, names: List<&2, String>, +A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +F: Nat,
    +hf: {CM.allf(W, names) == True{} : Bool}, +hno: {CM.ckok(CM.mrev(W, names, A), [], [], 0, True{}) == False{} : Bool})
    -> {wd(F, Tar.wc_turn(Tar.man_next(names, M.tup(A), CM.cfg(True{}, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}:
  match names:
    case Nil{}:
      ENDd(True{}, ot, hot, A, gz, level, dep, pay, out, W, th, F, hno)
    case Con{+h, +t}:
      match F:
        case 0n:
          M0d(True{}, ot, hot, h, t, M.tup(A), gz, level, dep, pay, out, W, th, Arr.BP.and.l(Tar.found(W, h), CM.allf(W, t), hf))
        case 1n+q:
          match q:
            case 0n:
              M1d(ot, hot, h, t, M.tup(A), gz, level, dep, pay, out, W, th, Arr.BP.and.l(Tar.found(W, h), CM.allf(W, t), hf))
            case 1n+r:
              Equal.trans(Bool, wd(2n+r, Tar.wc_turn(Tar.man_next(Con{h, t}, M.tup(A), CM.cfg(True{}, ot, gz, level, dep, pay)), out, W, th), W, th),
                wd(r, Tar.wc_turn(Tar.man_next(t, M.tup(Con{M.TmD{h, CM.sz(W, h)}, A}), CM.cfg(True{}, ot, gz, level, dep, pay)), out, W, th), W, th), True{},
                MAN1d(True{}, ot, hot, h, t, M.tup(A), gz, level, dep, pay, out, W, th, r, Arr.BP.and.l(Tar.found(W, h), CM.allf(W, t), hf)),
                MANd.T(ot, hot, t, Con{M.TmD{h, CM.sz(W, h)}, A}, gz, level, dep, pay, out, W, th, r, Arr.BP.and.r(Tar.found(W, h), CM.allf(W, t), hf), hno))

def MANd.F(+ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, names: List<&2, String>, +A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +F: Nat,
    +hf: {CM.allf(W, names) == True{} : Bool}, +hno: {CM.ckok(CM.mrev(W, names, A), [], [], 0, True{}) == False{} : Bool})
    -> {wd(F, Tar.wc_turn(Tar.man_next(names, M.tup(A), CM.cfg(False{}, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}:
  match names:
    case Nil{}:
      ENDd(False{}, ot, hot, A, gz, level, dep, pay, out, W, th, F, hno)
    case Con{+h, +t}:
    match F:
      case 0n:
        M0d(False{}, ot, hot, h, t, M.tup(A), gz, level, dep, pay, out, W, th, Arr.BP.and.l(Tar.found(W, h), CM.allf(W, t), hf))
      case 1n+q:
        Equal.trans(Bool, wd(1n+q, Tar.wc_turn(Tar.man_next(Con{h, t}, M.tup(A), CM.cfg(False{}, ot, gz, level, dep, pay)), out, W, th), W, th),
          wd(q, Tar.wc_turn(Tar.man_next(t, M.tup(Con{M.TmD{h, CM.sz(W, h)}, A}), CM.cfg(False{}, ot, gz, level, dep, pay)), out, W, th), W, th), True{},
          MAN1d(False{}, ot, hot, h, t, M.tup(A), gz, level, dep, pay, out, W, th, q, Arr.BP.and.l(Tar.found(W, h), CM.allf(W, t), hf)),
          MANd.F(ot, hot, t, Con{M.TmD{h, CM.sz(W, h)}, A}, gz, level, dep, pay, out, W, th, q, Arr.BP.and.r(Tar.found(W, h), CM.allf(W, t), hf), hno))

def MANd(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, names: List<&2, String>, +A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +F: Nat,
    +hf: {CM.allf(W, names) == True{} : Bool}, +hno: {CM.ckok(CM.mrev(W, names, A), [], [], 0, True{}) == False{} : Bool})
    -> {wd(F, Tar.wc_turn(Tar.man_next(names, M.tup(A), CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th) == True{} : Bool}:
  match vb:
    case True{}:
      MANd.T(ot, hot, names, A, gz, level, dep, pay, out, W, th, F, hf, hno)
    case False{}:
      MANd.F(ot, hot, names, A, gz, level, dep, pay, out, W, th, F, hf, hno)

def CS(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +F: Nat, +N: List<&2, String>, +gz: Bool, +level: U32, +W: List<&2, Tar.Wf>, +th: U32,
    +hf: {CM.allf(W, N) == True{} : Bool}, +hno: {CM.ckok(CM.mrev(W, N, []), [], [], 0, True{}) == False{} : Bool})
    -> {wd(F, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th) == True{} : Bool}:
  match F:
    case 0n:
      {==}
    case 1n+p:
      MANd(vb, ot, hot, N, [], gz, level, Tar.batch_depth(Tar.batch_chunk_budget(th)), (Tar.batch_chunk_budget(th) * 253952 : U32), [], W, th, p, hf, hno)

# tar c dies when its check fails
def DIED(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +N: List<&2, String>, +gz: Bool, +level: U32, +th: U32,
    +hf: {CM.allf(W, N) == True{} : Bool}, +hno: {CM.ckok(CM.mrev(W, N, []), [], [], 0, True{}) == False{} : Bool})
    -> {Tar.create_died_v(W, N, gz, vb, ot, level, th) == True{} : Bool}:
  +P = Arr.C4.Nat.up(32n, 1n)
  +e1 = Equal.cong(Tar.Wt, Bool, z => Tar.wc_died(z), Tar.wc_run(32n, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th), FU.wst(P, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th), FU.WRE(32n, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th, FU.WR(32n, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th)))
  +e2 = Equal.sym(Bool, wd(P, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th), Tar.wc_died(FU.wst(P, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th)), WD(P, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th))
  Equal.trans(Bool, Tar.wc_died(Tar.wc_run(32n, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th)), Tar.wc_died(FU.wst(P, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th)), True{}, e1,
    Equal.trans(Bool, Tar.wc_died(FU.wst(P, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th)), wd(P, Tar.wc_turn(Tar.create_start(N, gz, vb, ot, level), [], W, th), W, th), True{}, e2, CS(vb, ot, hot, P, N, gz, level, W, th, hf, hno)))

# Output and death
# ----------------

def KEB(b: Bool, out: List<&2, U32>, h: {Bool.not(b) == True{} : Bool}) -> {Tar.wc_keep(b, out) == [] : List<&2, U32>}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({Tar.wc_keep(True{}, out) == [] : List<&2, U32>}, h)
    case False{}:
      {==}

def KE(t: Tar.Wt, h: {Tar.wc_died(t) == True{} : Bool}) -> {Tar.wc_out(t) == [] : List<&2, U32>}:
  match t:
    case Tar.Wt{st, Tar.Wr{ans, out, stop}}:
      KEB(Tar.ended(stop, st), out, h)

# a dead tar c wrote nothing
def EMPTY(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, N: List<&2, String>, gz: Bool, +level: U32, +th: U32, h: {Tar.create_died_v(W, N, gz, vb, ot, level, th) == True{} : Bool})
    -> {Tar.run_create_v(W, N, gz, vb, ot, level, th) == [] : List<&2, U32>}:
  KE(Tar.create_run_v(W, N, gz, vb, ot, level, th), h)

def ne(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      True{}

def KNB(b: Bool, out: List<&2, U32>, h: {ne(Tar.wc_keep(b, out)) == True{} : Bool}) -> {Bool.not(b) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.not(False{}) == False{} : Bool}, h)

# a run that wrote something did not die
def KN(t: Tar.Wt, h: {ne(Tar.wc_out(t)) == True{} : Bool}) -> {Tar.wc_died(t) == False{} : Bool}:
  match t:
    case Tar.Wt{st, Tar.Wr{ans, out, stop}}:
      KNB(Tar.ended(stop, st), out, h)

def NA(xs: List<&2, U32>, -ys: List<&2, U32>, h: {ne(ys) == True{} : Bool}) -> {ne(T.app(xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{x, t}:
      {==}

# an archive is never empty (two zero blocks at least)
def AN(ms: List<&1, T.Member>) -> {ne(T.xarchive(ms)) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{T.Member{+n, +d}, t}:
      NA(T.xmember_bytes(n, d), T.xarchive(t), AN(t))

# nor is a gzip stream: its header sink comes first
def HQ(+level: U32, acc: List<&2, U32>) -> {ne(R.sink_onto(Gz.header(Words.sink_new(), level), acc)) == True{} : Bool}:
  {==}

def RQ(xs: List<&1, Words.Sink>, -ys: List<&1, Words.Sink>, acc: List<&2, U32>, h: @a: List<&2, U32> -> {ne(R.sinks_onto(ys, a)) == True{} : Bool}) -> {ne(R.sinks_onto(List.reverse.go(&1, Words.Sink, xs, ys), acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h(acc)
    case Con{x, t}:
      RQ(t, Con{x, ys}, acc, a => h(R.sink_onto(x, a)))

def GN(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +n: U32) -> {ne(R.gz_stream(level, crc, bs, n)) == True{} : Bool}:
  RQ(R.stream_parts(level, bs, [], [Gz.trailer(Words.sink_new(), crc, n)]), [Gz.header(Words.sink_new(), level)], [], a => HQ(level, a))
