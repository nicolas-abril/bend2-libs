# tar cz's appends: a gzip batch's parts, one append each, from emit_first
# (EM, an empty list one empty append) through parts_next (PN); the
# trailer, then the end (TRL); the gzip header, then the first batch
# (HEAD). Every append is SK. The output after the parts is pso, a fold of
# their bytes, reversed, onto the output; BR, PSA and SB tie it to the
# model's catb and sinks_bytes.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/concat.bend as Cn
import ../../deflate/roundtrip.bend as R
import ../../gzip-frame/gzip.bend as Gz
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./cm.bend as CM
import ./sk1.bend as SK

# The parts' output
# -----------------

# a part's turns: one each; emit_first's empty list still appends once
def plen(ps: List<&1, Words.Sink>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+plen(t)

def pn(ps: List<&1, Words.Sink>) -> Nat:
  match ps:
    case Nil{}:
      1n
    case Con{h, t}:
      1n+plen(t)

# out with each part's bytes appended, in order (reversed, as out is)
def pso(ps: List<&1, Words.Sink>, out: List<&2, U32>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      out
    case Con{p, t}:
      pso(t, Lk.rev_onto(R.sink_onto(p, []), out))

# Parts as Data
# -------------

# a list of Sinks with each array a Data tree
type PL is Data:
  PNil{}
  PCon{t: Arr.D.BT, cap: U32, pos: U32, rest: PL}

def up(d: PL) -> List<&1, Words.Sink>:
  match d:
    case PNil{}:
      []
    case PCon{t, cap, pos, r}:
      Con{Words.Sink{Arr.AR.toArr(t), cap, pos}, up(r)}

def mirl.c(-a: Array<U32>, +cap: U32, +pos: U32, -t: List<&1, Words.Sink>, ra: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == a : Array<U32>}>, rt: Sigma<&2, &2, PL, d => {up(d) == t : List<&1, Words.Sink>}>) -> Sigma<&2, &2, PL, d => {up(d) == Con{Words.Sink{a, cap, pos}, t} : List<&1, Words.Sink>}>:
  match ra:
    case (+x, +ea):
      match rt:
        case (+ds, +et):
          (PCon{x, cap, pos, ds}, Equal.trans(List<&1, Words.Sink>, Con{Words.Sink{Arr.AR.toArr(x), cap, pos}, up(ds)}, Con{Words.Sink{a, cap, pos}, up(ds)}, Con{Words.Sink{a, cap, pos}, t},
            Equal.cong(Array<U32>, List<&1, Words.Sink>, z => Con{Words.Sink{z, cap, pos}, up(ds)}, Arr.AR.toArr(x), a, ea),
            Equal.cong(List<&1, Words.Sink>, List<&1, Words.Sink>, z => Con{Words.Sink{a, cap, pos}, z}, up(ds), t, et)))

def mirl.s(p: Words.Sink, -t: List<&1, Words.Sink>, rt: Sigma<&2, &2, PL, d => {up(d) == t : List<&1, Words.Sink>}>) -> Sigma<&2, &2, PL, d => {up(d) == Con{p, t} : List<&1, Words.Sink>}>:
  match p:
    case Words.Sink{a, +cap, +pos}:
      mirl.c(a, cap, pos, t, SK.MIR(a), rt)

# every list of Sinks is up of a Data one
def MIRL(l: List<&1, Words.Sink>) -> Sigma<&2, &2, PL, d => {up(d) == l : List<&1, Words.Sink>}>:
  match l:
    case Nil{}:
      (PNil{}, {==})
    case Con{p, t}:
      mirl.s(p, t, MIRL(t))

# Machine steps
# -------------

def PN.d(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, d: PL, k: Tar.After, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(Nat.add(plen(up(d)), q), Tar.wc_turn(Tar.parts_next(up(d), k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(up(d), out), W, th), W, th) : List<&2, U32>}:
  match d:
    case PNil{}:
      {==}
    case PCon{+x, +cap, +pos, +r}:
      -L = List<&2, U32>
      +c = CM.cfg(vb, ot, True{}, level, dep, pay)
      +NO = Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(x), cap, pos}, []), out)
      -X0 = Tar.wc_go(1n+Nat.add(plen(up(r)), q), Tar.Wt{Tar.SParts{up(r), k, c}, Tar.wr_app(Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(x), out}, 0))}, W, th)
      -X1 = Tar.wc_go(Nat.add(plen(up(r)), q), Tar.wc_turn(Tar.parts_next(up(r), k, c), NO, W, th), W, th)
      -X2 = Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, c), pso(up(r), NO), W, th), W, th)
      Equal.trans(L, X0, X1, X2,
        Equal.cong(Tar.Rb, L, z => Tar.wc_go(1n+Nat.add(plen(up(r)), q), Tar.Wt{Tar.SParts{up(r), k, c}, Tar.wr_app(z)}, W, th),
          Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(x), out}, 0), Tar.Rb{Arr.AR.toArr(x), NO}, SK.SK.t(x, cap, pos, out)),
        PN.d(vb, ot, hot, r, k, level, dep, pay, NO, W, th, q))

def EM.d(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, d: PL, k: Tar.After, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(Nat.add(pn(up(d)), q), Tar.wc_turn(Tar.emit_first(up(d), k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(up(d), out), W, th), W, th) : List<&2, U32>}:
  match d:
    case PNil{}:
      {==}
    case PCon{+x, +cap, +pos, +r}:
      -L = List<&2, U32>
      +c = CM.cfg(vb, ot, True{}, level, dep, pay)
      +NO = Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(x), cap, pos}, []), out)
      -X0 = Tar.wc_go(1n+Nat.add(plen(up(r)), q), Tar.Wt{Tar.SParts{up(r), k, c}, Tar.wr_app(Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(x), out}, 0))}, W, th)
      -X1 = Tar.wc_go(Nat.add(plen(up(r)), q), Tar.wc_turn(Tar.parts_next(up(r), k, c), NO, W, th), W, th)
      -X2 = Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, c), pso(up(r), NO), W, th), W, th)
      Equal.trans(L, X0, X1, X2,
        Equal.cong(Tar.Rb, L, z => Tar.wc_go(1n+Nat.add(plen(up(r)), q), Tar.Wt{Tar.SParts{up(r), k, c}, Tar.wr_app(z)}, W, th),
          Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(x), out}, 0), Tar.Rb{Arr.AR.toArr(x), NO}, SK.SK.t(x, cap, pos, out)),
        PN.d(vb, ot, hot, r, k, level, dep, pay, NO, W, th, q))

def pn.m(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, -ps: List<&1, Words.Sink>, r: Sigma<&2, &2, PL, d => {up(d) == ps : List<&1, Words.Sink>}>, k: Tar.After, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(Nat.add(plen(ps), q), Tar.wc_turn(Tar.parts_next(ps, k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(ps, out), W, th), W, th) : List<&2, U32>}:
  match r:
    case (+d, +e):
      %e : {Tar.wc_go(Nat.add(plen(_), q), Tar.wc_turn(Tar.parts_next(_, k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(_, out), W, th), W, th) : List<&2, U32>}
      PN.d(vb, ot, hot, d, k, level, dep, pay, out, W, th, q)

def em.m(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, -ps: List<&1, Words.Sink>, r: Sigma<&2, &2, PL, d => {up(d) == ps : List<&1, Words.Sink>}>, k: Tar.After, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(Nat.add(pn(ps), q), Tar.wc_turn(Tar.emit_first(ps, k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(ps, out), W, th), W, th) : List<&2, U32>}:
  match r:
    case (+d, +e):
      %e : {Tar.wc_go(Nat.add(pn(_), q), Tar.wc_turn(Tar.emit_first(_, k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(_, out), W, th), W, th) : List<&2, U32>}
      EM.d(vb, ot, hot, d, k, level, dep, pay, out, W, th, q)

# the parts after the first, each one append
def PN(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, ps: List<&1, Words.Sink>, k: Tar.After, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(Nat.add(plen(ps), q), Tar.wc_turn(Tar.parts_next(ps, k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(ps, out), W, th), W, th) : List<&2, U32>}:
  pn.m(vb, ot, hot, ps, MIRL(ps), k, level, dep, pay, out, W, th, q)

# a gzip batch's parts, from emit_first (none: one empty append, out kept)
def EM(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, ps: List<&1, Words.Sink>, k: Tar.After, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(Nat.add(pn(ps), q), Tar.wc_turn(Tar.emit_first(ps, k, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.parts_next([], k, CM.cfg(vb, ot, True{}, level, dep, pay)), pso(ps, out), W, th), W, th) : List<&2, U32>}:
  em.m(vb, ot, hot, ps, MIRL(ps), k, level, dep, pay, out, W, th, q)

def trl.g(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, ob: Words.Sink, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(2n+q, Tar.wc_turn(Tar.trailer_go(ob, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(ob, []), out)) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, +cap, +pos}:
      Equal.cong(Tar.Rb, List<&2, U32>, z => Tar.wc_go(2n+q, Tar.Wt{Tar.SEnd{}, Tar.wr_app(z)}, W, th),
        Tar.rb_go(U32.to_nat(pos), Tar.Rb{a, out}, 0), Tar.Rb{a, Lk.rev_onto(R.sink_onto(Words.Sink{a, cap, pos}, []), out)}, SK.SK(a, cap, pos, out))

# the last batch's parts done: the trailer, then the run stops
def TRL(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +crc: U32, +total: U32, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(2n+q, Tar.wc_turn(Tar.parts_next([], Tar.KTrailer{crc, total}, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), crc, total), []), out)) : List<&2, U32>}:
  trl.g(vb, ot, hot, Gz.trailer(Words.sink_new(), crc, total), level, dep, pay, out, W, th, q)

def hd.g(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, ob: Words.Sink, ms: List<&1, Ustar.Tm>, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(1n+q, Tar.wc_turn(Tar.head_go(ob, ms, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.first_batch(ms, CM.cfg(vb, ot, True{}, level, dep, pay)), Lk.rev_onto(R.sink_onto(ob, []), out), W, th), W, th) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, +cap, +pos}:
      Equal.cong(Tar.Rb, List<&2, U32>, z => Tar.wc_go(1n+q, Tar.Wt{Tar.SHead{ms, CM.cfg(vb, ot, True{}, level, dep, pay)}, Tar.wr_app(z)}, W, th),
        Tar.rb_go(U32.to_nat(pos), Tar.Rb{a, out}, 0), Tar.Rb{a, Lk.rev_onto(R.sink_onto(Words.Sink{a, cap, pos}, []), out)}, SK.SK(a, cap, pos, out))

# the gzip header, then the first batch
def HEAD(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, ms: List<&1, Ustar.Tm>, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {Tar.wc_go(1n+q, Tar.wc_turn(Tar.begin_body(True{}, ms, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.first_batch(ms, CM.cfg(vb, ot, True{}, level, dep, pay)), Lk.rev_onto(R.sink_onto(Gz.header(Words.sink_new(), level), []), out), W, th), W, th) : List<&2, U32>}:
  hd.g(vb, ot, hot, Gz.header(Words.sink_new(), level), ms, level, dep, pay, out, W, th, q)

# The bridge to the model
# -----------------------

# pso over appended lists
def PSA(xs: List<&1, Words.Sink>, ys: List<&1, Words.Sink>, +out: List<&2, U32>) -> {pso(List.append(&1, Words.Sink, xs, ys), out) == pso(ys, pso(xs, out)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{p, t}:
      PSA(t, ys, Lk.rev_onto(R.sink_onto(p, []), out))

def ro.app(+xs: List<&2, U32>, +ys: List<&2, U32>, +out: List<&2, U32>) -> {Lk.rev_onto(Cn.lapp(xs, ys), out) == Lk.rev_onto(ys, Lk.rev_onto(xs, out)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      ro.app(t, ys, Con{h, out})

def rv(xs: List<&2, U32>, +a: List<&2, U32>) -> {List.reverse.go(&2, U32, Lk.rev_onto(xs, a), []) == List.reverse.go(&2, U32, a, xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      rv(t, Con{h, a})

def BR.d(d: PL, +out: List<&2, U32>) -> {pso(up(d), out) == Lk.rev_onto(Cn.catb(up(d), []), out) : List<&2, U32>}:
  match d:
    case PNil{}:
      {==}
    case PCon{+x, +cap, +pos, +r}:
      -L = List<&2, U32>
      +SO = R.sink_onto(Words.Sink{Arr.AR.toArr(x), cap, pos}, [])
      +C = Cn.catb(up(r), [])
      +NO = Lk.rev_onto(SO, out)
      +e1 = BR.d(r, NO)
      +e2 = Equal.sym(L, Lk.rev_onto(Cn.lapp(SO, C), out), Lk.rev_onto(C, NO), ro.app(SO, C, out))
      +e3 = Equal.cong(L, L, z => Lk.rev_onto(z, out), Cn.lapp(SO, C), R.sink_onto(Words.Sink{Arr.AR.toArr(x), cap, pos}, C),
        Equal.sym(L, R.sink_onto(Words.Sink{Arr.AR.toArr(x), cap, pos}, C), Cn.lapp(SO, C), Cn.so.split2(Words.Sink{Arr.AR.toArr(x), cap, pos}, [], C)))
      +X0 = pso(up(r), NO)
      +X1 = Lk.rev_onto(C, NO)
      +X2 = Lk.rev_onto(Cn.lapp(SO, C), out)
      +X3 = Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(x), cap, pos}, C), out)
      Equal.trans(L, X0, X1, X3, e1, Equal.trans(L, X1, X2, X3, e2, e3))

def SB.d(+d: PL) -> {List.reverse(&2, U32, pso(up(d), [])) == R.sinks_bytes(up(d)) : List<&2, U32>}:
  -L = List<&2, U32>
  +C = Cn.catb(up(d), [])
  +e1 = Equal.cong(L, L, z => List.reverse(&2, U32, z), pso(up(d), []), Lk.rev_onto(C, []), BR.d(d, []))
  +e2 = rv(C, [])
  +e3 = Equal.sym(L, R.sinks_bytes(up(d)), C, Cn.sb.cat(up(d)))
  +X0 = List.reverse(&2, U32, pso(up(d), []))
  +X1 = List.reverse(&2, U32, Lk.rev_onto(C, []))
  +X3 = R.sinks_bytes(up(d))
  Equal.trans(L, X0, X1, X3, e1, Equal.trans(L, X1, C, X3, e2, e3))

def br.m(-l: List<&1, Words.Sink>, r: Sigma<&2, &2, PL, d => {up(d) == l : List<&1, Words.Sink>}>, +out: List<&2, U32>) -> {pso(l, out) == Lk.rev_onto(Cn.catb(l, []), out) : List<&2, U32>}:
  match r:
    case (+d, +e):
      %e : {pso(_, out) == Lk.rev_onto(Cn.catb(_, []), out) : List<&2, U32>}
      BR.d(d, out)

def sb.m(-l: List<&1, Words.Sink>, r: Sigma<&2, &2, PL, d => {up(d) == l : List<&1, Words.Sink>}>) -> {List.reverse(&2, U32, pso(l, [])) == R.sinks_bytes(l) : List<&2, U32>}:
  match r:
    case (+d, +e):
      %e : {List.reverse(&2, U32, pso(_, [])) == R.sinks_bytes(_) : List<&2, U32>}
      SB.d(d)

# pso is the parts' bytes (catb) reversed onto out
def BR(l: List<&1, Words.Sink>, +out: List<&2, U32>) -> {pso(l, out) == Lk.rev_onto(Cn.catb(l, []), out) : List<&2, U32>}:
  br.m(l, MIRL(l), out)

# from an empty output, the run's bytes are the model's
def SB(l: List<&1, Words.Sink>) -> {List.reverse(&2, U32, pso(l, [])) == R.sinks_bytes(l) : List<&2, U32>}:
  sb.m(l, MIRL(l))
