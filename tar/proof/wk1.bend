# tar x's real walk (tar/core.bend: walk_next, walk_live and walk_emit
# with extract and not verbose, step's SXPut case, xr_put collecting each
# QPut as a Wf, xt_go and xt_turn) over the packed archive equals the
# members (WALKR), as tar5's WALK does for the model walk. The data read
# is rb_go (from off + 512 up, reversed onto []; DATA), the headers are
# tar5's (HDRM, HDR0); the files come out as wfs(members) after the files
# already written (wcat(reverse(files), ..)).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/proof/tar4.bend as T4
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ../../deflate/proof/chunks2.bend as C2
import ./wkx.bend as WX

# Files
# -----

# the members as the files tar x writes
def wfs(ms: List<&1, T.Member>) -> List<&2, Tar.Wf>:
  match ms:
    case Nil{}:
      []
    case Con{T.Member{name, data}, t}:
      Con{Tar.Wf{name, data}, wfs(t)}

def wcat(xs: List<&2, Tar.Wf>, ys: List<&2, Tar.Wf>) -> List<&2, Tar.Wf>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      Con{h, wcat(t, ys)}

def wcat.nil(xs: List<&2, Tar.Wf>) -> {wcat(xs, []) == xs : List<&2, Tar.Wf>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => Con{h, l}, wcat(t, []), t, wcat.nil(t))

def wcat.assoc(a: List<&2, Tar.Wf>, +b: List<&2, Tar.Wf>, +c: List<&2, Tar.Wf>) -> {wcat(wcat(a, b), c) == wcat(a, wcat(b, c)) : List<&2, Tar.Wf>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => Con{h, l}, wcat(wcat(t, b), c), wcat(t, wcat(b, c)), wcat.assoc(t, b, c))

# reversing onto acc is the reversal, then acc
def rvg(xs: List<&2, Tar.Wf>, +acc: List<&2, Tar.Wf>) -> {List.reverse.go(&2, Tar.Wf, xs, acc) == wcat(List.reverse.go(&2, Tar.Wf, xs, []), acc) : List<&2, Tar.Wf>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +r = List.reverse.go(&2, Tar.Wf, t, [])
      Equal.trans(List<&2, Tar.Wf>, List.reverse.go(&2, Tar.Wf, t, Con{h, acc}), wcat(r, Con{h, acc}), wcat(List.reverse.go(&2, Tar.Wf, t, [h]), acc),
        rvg(t, Con{h, acc}),
        Equal.sym(List<&2, Tar.Wf>, wcat(List.reverse.go(&2, Tar.Wf, t, [h]), acc), wcat(r, Con{h, acc}),
          Equal.trans(List<&2, Tar.Wf>, wcat(List.reverse.go(&2, Tar.Wf, t, [h]), acc), wcat(wcat(r, [h]), acc), wcat(r, Con{h, acc}),
            Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => wcat(l, acc), List.reverse.go(&2, Tar.Wf, t, [h]), wcat(r, [h]), rvg(t, [h])),
            wcat.assoc(r, [h], acc))))

# one more file written
def wstep(+files: List<&2, Tar.Wf>, +w: Tar.Wf, +rest: List<&2, Tar.Wf>) -> {wcat(List.reverse(&2, Tar.Wf, Con{w, files}), rest) == wcat(List.reverse(&2, Tar.Wf, files), Con{w, rest}) : List<&2, Tar.Wf>}:
  +r = List.reverse.go(&2, Tar.Wf, files, [])
  Equal.trans(List<&2, Tar.Wf>, wcat(List.reverse.go(&2, Tar.Wf, files, [w]), rest), wcat(wcat(r, [w]), rest), wcat(r, Con{w, rest}),
    Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => wcat(l, rest), List.reverse.go(&2, Tar.Wf, files, [w]), wcat(r, [w]), rvg(files, [w])),
    wcat.assoc(r, [w], rest))

# Byte lists
# ----------

def rvu(xs: List<&2, U32>, acc: List<&2, U32>) -> {List.reverse.go(&2, U32, xs, acc) == Lk.rev_onto(xs, acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      rvu(t, Con{h, acc})

def roro(x: List<&2, U32>, +acc: List<&2, U32>, +y: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(x, acc), y) == Lk.rev_onto(acc, T.app(x, y)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      roro(t, Con{h, acc}, y)

# xr_put's reversal undoes rb_go's
def RVD(+data: List<&2, U32>) -> {List.reverse(&2, U32, Lk.rev_onto(data, [])) == data : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.reverse.go(&2, U32, Lk.rev_onto(data, []), []), Lk.rev_onto(Lk.rev_onto(data, []), []), data, rvu(Lk.rev_onto(data, []), []),
    Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(data, []), []), T.app(data, []), data, roro(data, [], []), T1.app.nil(data)))

# Safe names
# ----------

# every member's name is one tar x writes as it is (Tar.name_ok: relative,
# not empty, no ".." component)
def nm_ok(ms: List<&1, T.Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{T.Member{name, data}, t}:
      Tar.name_ok(name) && nm_ok(t)

# names of at most 4096 bytes (a pax record's limit)
def nl_ok(ms: List<&1, T.Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{T.Member{name, data}, t}:
      Bool.and(Nat.is_lt(String.length(name), 4097n), nl_ok(t))

def not.t(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

def nok.h(+s: String, h: {Tar.name_ok(s) == True{} : Bool}) -> {Ustar.head_is(s, 47) == False{} : Bool}:
  not.t(Ustar.head_is(s, 47), Arr.BP.and.l(Bool.not(Ustar.head_is(s, 47)), Bool.not(Tar.unsafe(s)), h))

def nok.u(+s: String, h: {Tar.name_ok(s) == True{} : Bool}) -> {Tar.unsafe(s) == False{} : Bool}:
  not.t(Tar.unsafe(s), Arr.BP.and.r(Bool.not(Ustar.head_is(s, 47)), Bool.not(Tar.unsafe(s)), h))

def CL0(s: String) -> {Tar.clean(s, False{}) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# a regular member with a safe name is put as it is
def EMIT(+p: Nat, -a: Array<U32>, +name: String, +sz: U32, +off: U32, +n: U32, +h: {Tar.name_ok(name) == True{} : Bool}) -> {Tar.walk_emit(True{}, True{}, False{}, p, a, name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), sz}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}:
  %Equal.sym(Bool, Ustar.head_is(name, 47), False{}, nok.h(name, h)) : {Tar.walk_put(Tar.unsafe(Tar.clean(name, _)), False{}, p, a, Tar.clean(name, _), name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), sz}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}
  %Equal.sym(String, Tar.clean(name, False{}), name, CL0(name)) : {Tar.walk_put(Tar.unsafe(_), False{}, p, a, _, name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), sz}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}
  %Equal.sym(Bool, Tar.unsafe(name), False{}, nok.u(name, h)) : {Tar.walk_put(_, False{}, p, a, name, name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), sz}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}
  {==}

# verbose, its line comes first
def EMITv(+p: Nat, -a: Array<U32>, +name: String, +sz: U32, +off: U32, +n: U32, +h: {Tar.name_ok(name) == True{} : Bool}) -> {Tar.walk_emit(True{}, True{}, True{}, p, a, name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}:
  %Equal.sym(Bool, Ustar.head_is(name, 47), False{}, nok.h(name, h)) : {Tar.walk_put(Tar.unsafe(Tar.clean(name, _)), True{}, p, a, Tar.clean(name, _), name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}
  %Equal.sym(String, Tar.clean(name, False{}), name, CL0(name)) : {Tar.walk_put(Tar.unsafe(_), True{}, p, a, _, name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}
  %Equal.sym(Bool, Tar.unsafe(name), False{}, nok.u(name, h)) : {Tar.walk_put(_, True{}, p, a, name, name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}
  {==}

# Reading up
# ----------

# positions P .. P + k - 1 reversed onto acc (rb_go's list)
def RAp(+rs: List<&2, U32>, k: Nat, +P: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+p:
      RAp(rs, p, 1n+P, Con{Pk.Sp(rs, P), acc})

# rb_go reads k bytes up from P
def RBR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, k: Nat, +P: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Lk.Bd(d)) == True{} : Bool}) -> {Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(Pk.packr(d, rs)), acc}, j) == Tar.Rb{Arr.AR.toArr(Pk.packr(d, rs)), RAp(rs, k, P, acc)} : Tar.Rb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{Pk.Sp(rs, P), acc}
      +B = Lk.Bd(d)
      Equal.trans(Tar.Rb, Tar.rb_go(p, Tar.rb_cons(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), acc), (j + 1 : U32)), Tar.rb_go(p, Tar.rb_cons((Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), acc), (j + 1 : U32)), Tar.Rb{Arr.AR.toArr(Pk.packr(d, rs)), RAp(rs, p, 1n+P, c)},
        Equal.cong(Array<U32> & U32, Tar.Rb, r => Tar.rb_go(p, Tar.rb_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), T4.RDB(d, hd, rs, hl, j, P, hj, T4.ab.p(P, p, B, hb))),
        RBR(d, hd, h2, rs, hl, p, 1n+P, c, (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, T4.ab.s(P, p, B, hb)), T4.ab.lt(P, p, B, hb)))

# URp peeled from the bottom
def URb(+rs: List<&2, U32>, p: Nat, +P: Nat, +acc: List<&2, U32>) -> {T3.URp(rs, 1n+p, P, acc) == Con{Pk.Sp(rs, P), T3.URp(rs, p, 1n+P, acc)} : List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => Con{Pk.Sp(rs, z), acc}, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P))
    case 1n+(+q):
      +a2 : List<&2, U32> = Con{Pk.Sp(rs, Nat.add(P, 1n+q)), acc}
      Equal.trans(List<&2, U32>, T3.URp(rs, 1n+q, P, a2), Con{Pk.Sp(rs, P), T3.URp(rs, q, 1n+P, a2)}, Con{Pk.Sp(rs, P), T3.URp(rs, q, 1n+P, Con{Pk.Sp(rs, 1n+Nat.add(P, q)), acc})},
        URb(rs, q, P, a2),
        Equal.cong(Nat, List<&2, U32>, z => Con{Pk.Sp(rs, P), T3.URp(rs, q, 1n+P, Con{Pk.Sp(rs, z), acc})}, Nat.add(P, 1n+q), 1n+Nat.add(P, q), Arr.C4.Nat.add_succ(P, q)))

# the ascending read is the descending one reversed
def RAU(+rs: List<&2, U32>, k: Nat, +P: Nat, +acc: List<&2, U32>) -> {RAp(rs, k, P, acc) == Lk.rev_onto(T3.URp(rs, k, P, []), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{Pk.Sp(rs, P), acc}
      Equal.trans(List<&2, U32>, RAp(rs, p, 1n+P, c), Lk.rev_onto(T3.URp(rs, p, 1n+P, []), c), Lk.rev_onto(T3.URp(rs, 1n+p, P, []), acc),
        RAU(rs, p, 1n+P, c),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, acc), Con{Pk.Sp(rs, P), T3.URp(rs, p, 1n+P, [])}, T3.URp(rs, 1n+p, P, []), Equal.sym(List<&2, U32>, T3.URp(rs, 1n+p, P, []), Con{Pk.Sp(rs, P), T3.URp(rs, p, 1n+P, [])}, URb(rs, p, P, []))))

# a member's data read by rb_go (tar5's RNG for unpack_go)
def DATA(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == T.app(pre2, T.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}) -> {Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start) == Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])} : Tar.Rb}:
  +rs = Lk.rev_onto(xs, [])
  +P = Pk.lenn(pre2)
  +K = Pk.lenn(data)
  +R0 = Lk.rev_onto(T.app(pre2, T.app(data, post)), [])
  +eU = Equal.trans(List<&2, U32>, T3.URp(rs, K, P, []), T3.URp(R0, K, P, []), data, Equal.cong(List<&2, U32>, List<&2, U32>, l => T3.URp(Lk.rev_onto(l, []), K, P, []), xs, T.app(pre2, T.app(data, post)), hx2),
    Equal.trans(List<&2, U32>, T3.URp(R0, K, P, []), T3.URz(T.app(data, post), K, []), data, T3.URE(pre2, T.app(data, post), K, []), T3.URD(data, post, hbd)))
  Equal.trans(Tar.Rb, Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), Tar.rb_go(K, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])},
    Equal.cong(Nat, Tar.Rb, k => Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), U32.to_nat(sz), K, hsz),
    Equal.trans(Tar.Rb, Tar.rb_go(K, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), RAp(rs, K, P, [])}, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])},
      RBR(d, hd, h2, rs, hl, K, P, [], start, hst, hb),
      Equal.cong(List<&2, U32>, Tar.Rb, l => Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l}, RAp(rs, K, P, []), Lk.rev_onto(data, []),
        Equal.trans(List<&2, U32>, RAp(rs, K, P, []), Lk.rev_onto(T3.URp(rs, K, P, []), []), Lk.rev_onto(data, []), RAU(rs, K, P, []),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, []), T3.URp(rs, K, P, []), data, eU)))))

# One member
# ----------

# A member's turns, from its header as header_at_x reads it (at o, its
# own header, whose data starts at o + 512 = |pre2|)
def TURNG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +name: String, +data: List<&2, U32>, +off: U32, +o: U32, +n: U32,
    +eh: {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, R.len(data), 48, o, False{}} : Ustar.Hdr},
    +pre2: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == T.app(pre2, T.app(data, post)) : List<&2, U32>}, +hst: {U32.to_nat((o + 512 : U32)) == Pk.lenn(pre2) : Nat}, +hsz: {U32.to_nat(R.len(data)) == Pk.lenn(data) : Nat}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hbr: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}, +hok: {Tar.name_ok(name) == True{} : Bool}, +p: Nat, +files: List<&2, Tar.Wf>)
    -> {Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files) == Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}:
  +sz = R.len(data)
  %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, o, False{}}, eh) : {Tar.xt_turn(Tar.walk_next(1n+p, _, n, True{}, False{}), files) == Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  %Equal.sym(Tar.Go, Tar.walk_emit(True{}, True{}, False{}, p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, o, n), Tar.Go{Tar.QPut{name, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (o + 512 : U32), sz}, Tar.SXPut{p, o, sz, n, True{}, False{}}}, EMIT(p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, o, n, hok)) : {Tar.xt_turn(_, files) == Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  %Equal.sym(Tar.Rb, Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, (o + 512 : U32)), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])}, DATA(d, hd, h2, xs, hl, pre2, data, post, hx2, (o + 512 : U32), hst, sz, hsz, hbd, hbr)) : {Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.xr_put(name, _, files)} == Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  Equal.cong(List<&2, U32>, Tar.Xt, l => Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, l}, files}, False{}}}, List.reverse(&2, U32, Lk.rev_onto(data, [])), data, RVD(data))

def TURNGv1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +name: String, +data: List<&2, U32>, +off: U32, +o: U32, +n: U32,
    +eh: {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, R.len(data), 48, o, False{}} : Ustar.Hdr}, +hok: {Tar.name_ok(name) == True{} : Bool}, +p: Nat, +files: List<&2, Tar.Wf>)
    -> {Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files) == Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}} : Tar.Xt}:
  +sz = R.len(data)
  %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, o, False{}}, eh) : {Tar.xt_turn(Tar.walk_next(1n+p, _, n, True{}, True{}), files) == Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}} : Tar.Xt}
  %Equal.sym(Tar.Go, Tar.walk_emit(True{}, True{}, True{}, p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, o, n), Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, sz, n, True{}, True{}}}, EMITv(p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, o, n, hok)) : {Tar.xt_turn(_, files) == Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}} : Tar.Xt}
  {==}

def TURNGv2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +name: String, +data: List<&2, U32>, +o: U32, +n: U32,
    +pre2: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == T.app(pre2, T.app(data, post)) : List<&2, U32>}, +hst: {U32.to_nat((o + 512 : U32)) == Pk.lenn(pre2) : Nat}, +hsz: {U32.to_nat(R.len(data)) == Pk.lenn(data) : Nat}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hbr: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}, +p: Nat, +files: List<&2, Tar.Wf>)
    -> {Tar.xt_turn(Tar.step(Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.AGo{}), files) == Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}:
  +sz = R.len(data)
  %Equal.sym(Tar.Rb, Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, (o + 512 : U32)), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])}, DATA(d, hd, h2, xs, hl, pre2, data, post, hx2, (o + 512 : U32), hst, sz, hsz, hbd, hbr)) : {Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, True{}}, Tar.xr_put(name, _, files)} == Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  Equal.cong(List<&2, U32>, Tar.Xt, l => Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, l}, files}, False{}}}, List.reverse(&2, U32, Lk.rev_onto(data, [])), data, RVD(data))

# The walk
# --------

# the run stops with the files written so far
def END(F: Nat, +files: List<&2, Tar.Wf>) -> {Tar.xt_go(F, Tar.Xt{Tar.SEnd{}, Tar.Xr{Tar.AGo{}, files, True{}}}) == wcat(List.reverse(&2, Tar.Wf, files), []) : List<&2, Tar.Wf>}:
  match F:
    case 0n:
      Equal.sym(List<&2, Tar.Wf>, wcat(List.reverse(&2, Tar.Wf, files), []), List.reverse(&2, Tar.Wf, files), wcat.nil(List.reverse(&2, Tar.Wf, files)))
    case 1n+G:
      Equal.sym(List<&2, Tar.Wf>, wcat(List.reverse(&2, Tar.Wf, files), []), List.reverse(&2, Tar.Wf, files), wcat.nil(List.reverse(&2, Tar.Wf, files)))

# tar x's walk from the header at off (pre's end) writes the members
# after files; f is the walk's fuel, F (>= f) the run's
def WALKR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, T5.Md>, f: Nat, F: Nat, +files: List<&2, Tar.Wf>, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == T.app(pre, T.xarchive(T5.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {nl_ok(T5.mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.xarchive(T5.mup(c))), Nat.mul(f, 512n)) == True{} : Bool}, +hF: {Nat.is_lt(f, 1n+F) == True{} : Bool}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(f, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(c))) : List<&2, Tar.Wf>}:
  match c:
    case Nil{}:
      match f:
        case 0n:
          END(F, files)
        case 1n+(+p):
          %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}}, T5.HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN)) : {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.hx_go(_, n), n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), []) : List<&2, Tar.Wf>}
          END(F, files)
    case Con{T5.Md{+name, +data}, +t}:
      match f:
        case 0n:
          +X = Pk.lenn(T.xarchive(T5.mup(Con{T5.Md{name, data}, t})))
          Arr.C1.Bool.clash.ft({Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(0n, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(X, 0n), True{}, Equal.sym(Bool, Nat.is_lt(X, 0n), False{}, Arr.V.Lt.no0(X)), hf))
        case 1n+(+p):
          match F:
            case 0n:
              Arr.C1.Bool.clash.ft({Tar.xt_go(0n, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Arr.V.Lt.no0(p)), hF))
            case 1n+(+G):
              +sz = R.len(data)
              +L = Pk.lenn(pre)
              +B = Lk.Bd(d)
              +bp = Ustar.needs_pax(name)
              +MB = T.xmember_bytes(name, data)
              +Rt = T.xarchive(T5.mup(t))
              +HB = T.str_bytes(Ustar.entry_head(name, sz))
              +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
              +ld = Pk.lenn(data)
              +lp = Pk.lenn(PD)
              +E = U32.to_nat(Ustar.entry_len(name))
              +hc = Arr.BP.and.l(T.nchars_ok(name), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.nchars_ok(name), T.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok))
              +hbd = Arr.BP.and.r(T.nchars_ok(name), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.nchars_ok(name), T.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok))
              +okt = Arr.BP.and.r(Bool.and(T.nchars_ok(name), T.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
              +hok = Arr.BP.and.l(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
              +snt = Arr.BP.and.r(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
              +hb = Arr.BP.and.l(Nat.is_lt(String.length(name), 4097n), nl_ok(T5.mup(t)), nl)
              +nlt = Arr.BP.and.r(Nat.is_lt(String.length(name), 4097n), nl_ok(T5.mup(t)), nl)
              +hne = WX.HNE(name, hok)
              +pre2 = T.app(pre, HB)
              +Z = T.app(data, T.app(PD, Rt))
              +hx2 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(MB, Rt)), T.app(pre2, Z), hx, WX.XB(pre, name, data, Rt))
              +lp2 = WX.XLP2(pre, name, sz, hc, hb)
              +eS = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Nat.add(ld, Pk.lenn(T.app(PD, Rt)))), Nat.add(Nat.add(Pk.lenn(pre2), ld), Pk.lenn(T.app(PD, Rt))),
                Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(Z)), Nat.add(Pk.lenn(pre2), Nat.add(ld, Pk.lenn(T.app(PD, Rt)))), T5.lenx(xs, pre2, Z, hx2), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre2), z), Pk.lenn(Z), Nat.add(ld, Pk.lenn(T.app(PD, Rt))), T1.lenn.app(data, T.app(PD, Rt)))),
                Equal.sym(Nat, Nat.add(Nat.add(Pk.lenn(pre2), ld), Pk.lenn(T.app(PD, Rt))), Nat.add(Pk.lenn(pre2), Nat.add(ld, Pk.lenn(T.app(PD, Rt)))), Arr.C4.Nat.add_assoc(Pk.lenn(pre2), ld, Pk.lenn(T.app(PD, Rt)))))
              +hbr = T5.pref.lt(Pk.lenn(xs), Nat.add(Pk.lenn(pre2), ld), Pk.lenn(T.app(PD, Rt)), B, eS, hN)
              +hld = T5.ltB(ld, Nat.add(Pk.lenn(pre2), ld), B, T2.le.addl(Pk.lenn(pre2), ld), hbr)
              +hsz = T2.len.v(data, d, h2, hld)
              +hP2 = T5.ltB(Pk.lenn(pre2), Nat.add(Pk.lenn(pre2), ld), B, T4.le.addr(Pk.lenn(pre2), ld), hbr)
              +hB = T2.lt.sub(Nat.add(L, E), Pk.lenn(pre2), B, Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, E), lp2), hP2)
              +hst0 = WX.XST(bp, d, h2, name, off, L, hoff, hb, hB)
              +hst = Equal.trans(Nat, U32.to_nat((WX.xoff(bp, name, off) + 512 : U32)), Nat.add(L, E), Pk.lenn(pre2), hst0, Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, E), lp2))
              +hM0 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(pre2), 1n+Pk.lenn(xs)), Nat.is_lt(Pk.lenn(pre2), 1n+Nat.add(Pk.lenn(pre2), Pk.lenn(Z))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.lenn(pre2), 1n+z), Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(Z)), T5.lenx(xs, pre2, Z, hx2)), C2.le.addr(Pk.lenn(pre2), Pk.lenn(Z)))
              +hM = Equal.trans(Bool, Nat.is_lt(Nat.add(L, E), 1n+Pk.lenn(xs)), Nat.is_lt(Pk.lenn(pre2), 1n+Pk.lenn(xs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Pk.lenn(xs)), Nat.add(L, E), Pk.lenn(pre2), Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, E), lp2)), hM0)
              +eh = WX.XEH(bp, d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hc, hb, hne, {==}, hM)
              +o = WX.xoff(bp, name, off)
              +pre1 = T.app(pre, MB)
              +hx1 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(MB, Rt)), T.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, T.app(pre1, Rt), T.app(pre, T.app(MB, Rt)), T1.app.assoc(pre, MB, Rt)))
              +hlp = Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz))))
              +hp1 = T5.pref.lt(Pk.lenn(xs), Pk.lenn(pre1), Pk.lenn(Rt), B, T5.lenx(xs, pre1, Rt, hx1), hN)
              +lpre1 = WX.XLP(pre, name, data, hc, hb)
              +hB3 = T2.lt.sub(Nat.add(Nat.add(Nat.add(L, E), ld), lp), Pk.lenn(pre1), B, Equal.sym(Nat, Pk.lenn(pre1), Nat.add(Nat.add(Nat.add(L, E), ld), lp), lpre1), hp1)
              +hoff1 = Equal.trans(Nat, U32.to_nat(Tar.next_off(o, sz)), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Pk.lenn(pre1), WX.XNO(d, h2, o, Nat.add(L, E), hst0, sz, ld, hsz, lp, hlp, hB3), Equal.sym(Nat, Pk.lenn(pre1), Nat.add(Nat.add(Nat.add(L, E), ld), lp), lpre1))
              +Q1 = Nat.add(Nat.add(Q, WX.qE(bp, name)), Pk.q4(Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))))
              +hQ1 = Equal.trans(Nat, Nat.double(Nat.double(Q1)), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Pk.lenn(pre1), WX.XQ(Q, L, hQ, name, hb, sz, ld, hsz, lp, hlp), Equal.sym(Nat, Pk.lenn(pre1), Nat.add(Nat.add(Nat.add(L, E), ld), lp), lpre1))
              +hf1 = WX.XF(name, data, Rt, p, hc, hb, hf)
              +nx = Tar.next_off(o, sz)
              +W : Tar.Wf = Tar.Wf{name, data}
              Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(1n+G, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)), Tar.xt_go(1n+G, Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}), wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))),
                Equal.cong(Tar.Xt, List<&2, Tar.Wf>, x => Tar.xt_go(1n+G, x), Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files), Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}, TURNG(d, hd, h2, xs, hl, name, data, off, o, n, eh, pre2, T.app(PD, Rt), hx2, hst, hsz, hbd, hbr, hok, p, files)),
                Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(G, Tar.xt_turn(Tar.walk_next(p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nx, n), n, True{}, False{}), Con{W, files})), wcat(List.reverse(&2, Tar.Wf, Con{W, files}), wfs(T5.mup(t))), wcat(List.reverse(&2, Tar.Wf, files), Con{W, wfs(T5.mup(t))}),
                  WALKR(d, hd, h2, xs, hl, t, p, G, Con{W, files}, pre1, nx, Q1, n, hn, hN, hx1, hoff1, hQ1, okt, snt, nlt, hf1, hF),
                  wstep(files, W, wfs(T5.mup(t)))))

# verbose: two turns a member
def WALKR.T(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, T5.Md>, f: Nat, F: Nat, +files: List<&2, Tar.Wf>, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == T.app(pre, T.xarchive(T5.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {nl_ok(T5.mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.xarchive(T5.mup(c))), Nat.mul(f, 512n)) == True{} : Bool}, +hF: {Nat.is_lt(Nat.double(f), 1n+F) == True{} : Bool}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(f, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(c))) : List<&2, Tar.Wf>}:
  match c:
    case Nil{}:
      match f:
        case 0n:
          END(F, files)
        case 1n+(+p):
          %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}}, T5.HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN)) : {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.hx_go(_, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), []) : List<&2, Tar.Wf>}
          END(F, files)
    case Con{T5.Md{+name, +data}, +t}:
      match f:
        case 0n:
          +X = Pk.lenn(T.xarchive(T5.mup(Con{T5.Md{name, data}, t})))
          Arr.C1.Bool.clash.ft({Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(0n, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(X, 0n), True{}, Equal.sym(Bool, Nat.is_lt(X, 0n), False{}, Arr.V.Lt.no0(X)), hf))
        case 1n+(+p):
          match F:
            case 0n:
              Arr.C1.Bool.clash.ft({Tar.xt_go(0n, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(1n+Nat.double(p), 0n), True{}, Equal.sym(Bool, Nat.is_lt(1n+Nat.double(p), 0n), False{}, Arr.V.Lt.no0(1n+Nat.double(p))), hF))
            case 1n+(+G):
              match G:
                case 0n:
                  Arr.C1.Bool.clash.ft({Tar.xt_go(1n+0n, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.double(p), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(p), 0n), False{}, Arr.V.Lt.no0(Nat.double(p))), hF))
                case 1n+(+G2):
                  +sz = R.len(data)
                  +L = Pk.lenn(pre)
                  +B = Lk.Bd(d)
                  +bp = Ustar.needs_pax(name)
                  +MB = T.xmember_bytes(name, data)
                  +Rt = T.xarchive(T5.mup(t))
                  +HB = T.str_bytes(Ustar.entry_head(name, sz))
                  +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
                  +ld = Pk.lenn(data)
                  +lp = Pk.lenn(PD)
                  +E = U32.to_nat(Ustar.entry_len(name))
                  +hc = Arr.BP.and.l(T.nchars_ok(name), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.nchars_ok(name), T.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok))
                  +hbd = Arr.BP.and.r(T.nchars_ok(name), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.nchars_ok(name), T.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok))
                  +okt = Arr.BP.and.r(Bool.and(T.nchars_ok(name), T.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
                  +hok = Arr.BP.and.l(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
                  +snt = Arr.BP.and.r(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
                  +hb = Arr.BP.and.l(Nat.is_lt(String.length(name), 4097n), nl_ok(T5.mup(t)), nl)
                  +nlt = Arr.BP.and.r(Nat.is_lt(String.length(name), 4097n), nl_ok(T5.mup(t)), nl)
                  +hne = WX.HNE(name, hok)
                  +pre2 = T.app(pre, HB)
                  +Z = T.app(data, T.app(PD, Rt))
                  +hx2 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(MB, Rt)), T.app(pre2, Z), hx, WX.XB(pre, name, data, Rt))
                  +lp2 = WX.XLP2(pre, name, sz, hc, hb)
                  +eS = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Nat.add(ld, Pk.lenn(T.app(PD, Rt)))), Nat.add(Nat.add(Pk.lenn(pre2), ld), Pk.lenn(T.app(PD, Rt))),
                    Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(Z)), Nat.add(Pk.lenn(pre2), Nat.add(ld, Pk.lenn(T.app(PD, Rt)))), T5.lenx(xs, pre2, Z, hx2), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre2), z), Pk.lenn(Z), Nat.add(ld, Pk.lenn(T.app(PD, Rt))), T1.lenn.app(data, T.app(PD, Rt)))),
                    Equal.sym(Nat, Nat.add(Nat.add(Pk.lenn(pre2), ld), Pk.lenn(T.app(PD, Rt))), Nat.add(Pk.lenn(pre2), Nat.add(ld, Pk.lenn(T.app(PD, Rt)))), Arr.C4.Nat.add_assoc(Pk.lenn(pre2), ld, Pk.lenn(T.app(PD, Rt)))))
                  +hbr = T5.pref.lt(Pk.lenn(xs), Nat.add(Pk.lenn(pre2), ld), Pk.lenn(T.app(PD, Rt)), B, eS, hN)
                  +hld = T5.ltB(ld, Nat.add(Pk.lenn(pre2), ld), B, T2.le.addl(Pk.lenn(pre2), ld), hbr)
                  +hsz = T2.len.v(data, d, h2, hld)
                  +hP2 = T5.ltB(Pk.lenn(pre2), Nat.add(Pk.lenn(pre2), ld), B, T4.le.addr(Pk.lenn(pre2), ld), hbr)
                  +hB = T2.lt.sub(Nat.add(L, E), Pk.lenn(pre2), B, Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, E), lp2), hP2)
                  +hst0 = WX.XST(bp, d, h2, name, off, L, hoff, hb, hB)
                  +hst = Equal.trans(Nat, U32.to_nat((WX.xoff(bp, name, off) + 512 : U32)), Nat.add(L, E), Pk.lenn(pre2), hst0, Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, E), lp2))
                  +hM0 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(pre2), 1n+Pk.lenn(xs)), Nat.is_lt(Pk.lenn(pre2), 1n+Nat.add(Pk.lenn(pre2), Pk.lenn(Z))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.lenn(pre2), 1n+z), Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(Z)), T5.lenx(xs, pre2, Z, hx2)), C2.le.addr(Pk.lenn(pre2), Pk.lenn(Z)))
                  +hM = Equal.trans(Bool, Nat.is_lt(Nat.add(L, E), 1n+Pk.lenn(xs)), Nat.is_lt(Pk.lenn(pre2), 1n+Pk.lenn(xs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Pk.lenn(xs)), Nat.add(L, E), Pk.lenn(pre2), Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, E), lp2)), hM0)
                  +eh = WX.XEH(bp, d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hc, hb, hne, {==}, hM)
                  +o = WX.xoff(bp, name, off)
                  +pre1 = T.app(pre, MB)
                  +hx1 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(MB, Rt)), T.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, T.app(pre1, Rt), T.app(pre, T.app(MB, Rt)), T1.app.assoc(pre, MB, Rt)))
                  +hlp = Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz))))
                  +hp1 = T5.pref.lt(Pk.lenn(xs), Pk.lenn(pre1), Pk.lenn(Rt), B, T5.lenx(xs, pre1, Rt, hx1), hN)
                  +lpre1 = WX.XLP(pre, name, data, hc, hb)
                  +hB3 = T2.lt.sub(Nat.add(Nat.add(Nat.add(L, E), ld), lp), Pk.lenn(pre1), B, Equal.sym(Nat, Pk.lenn(pre1), Nat.add(Nat.add(Nat.add(L, E), ld), lp), lpre1), hp1)
                  +hoff1 = Equal.trans(Nat, U32.to_nat(Tar.next_off(o, sz)), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Pk.lenn(pre1), WX.XNO(d, h2, o, Nat.add(L, E), hst0, sz, ld, hsz, lp, hlp, hB3), Equal.sym(Nat, Pk.lenn(pre1), Nat.add(Nat.add(Nat.add(L, E), ld), lp), lpre1))
                  +Q1 = Nat.add(Nat.add(Q, WX.qE(bp, name)), Pk.q4(Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))))
                  +hQ1 = Equal.trans(Nat, Nat.double(Nat.double(Q1)), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Pk.lenn(pre1), WX.XQ(Q, L, hQ, name, hb, sz, ld, hsz, lp, hlp), Equal.sym(Nat, Pk.lenn(pre1), Nat.add(Nat.add(Nat.add(L, E), ld), lp), lpre1))
                  +hf1 = WX.XF(name, data, Rt, p, hc, hb, hf)
                  +nx = Tar.next_off(o, sz)
                  +W : Tar.Wf = Tar.Wf{name, data}
                  Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(2n+G2, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)), Tar.xt_go(2n+G2, Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}}), wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))),
                    Equal.cong(Tar.Xt, List<&2, Tar.Wf>, x => Tar.xt_go(2n+G2, x), Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files), Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}}, TURNGv1(d, hd, h2, xs, hl, name, data, off, o, n, eh, hok, p, files)),
                    Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(1n+G2, Tar.xt_turn(Tar.step(Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.AGo{}), files)), Tar.xt_go(1n+G2, Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}), wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))),
                      Equal.cong(Tar.Xt, List<&2, Tar.Wf>, x => Tar.xt_go(1n+G2, x), Tar.xt_turn(Tar.step(Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, o, R.len(data), n, True{}, True{}}, Tar.AGo{}), files), Tar.Xt{Tar.SXPut{p, o, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}, TURNGv2(d, hd, h2, xs, hl, name, data, o, n, pre2, T.app(PD, Rt), hx2, hst, hsz, hbd, hbr, p, files)),
                      Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(G2, Tar.xt_turn(Tar.walk_next(p, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nx, n), n, True{}, True{}), Con{W, files})), wcat(List.reverse(&2, Tar.Wf, Con{W, files}), wfs(T5.mup(t))), wcat(List.reverse(&2, Tar.Wf, files), Con{W, wfs(T5.mup(t))}),
                        WALKR.T(d, hd, h2, xs, hl, t, p, G2, Con{W, files}, pre1, nx, Q1, n, hn, hN, hx1, hoff1, hQ1, okt, snt, nlt, hf1, hF),
                        wstep(files, W, wfs(T5.mup(t))))))

# the walk's turns: a member each, two when verbose
def wf(+vb: Bool, f: Nat) -> Nat:
  match vb:
    case True{}:
      Nat.double(f)
    case False{}:
      f

# tar x's walk, verbose or not
def WALKRv(+vb: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, T5.Md>, f: Nat, F: Nat, +files: List<&2, Tar.Wf>, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == T.app(pre, T.xarchive(T5.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {nl_ok(T5.mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.xarchive(T5.mup(c))), Nat.mul(f, 512n)) == True{} : Bool}, +hF: {Nat.is_lt(wf(vb, f), 1n+F) == True{} : Bool}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(f, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, vb), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(c))) : List<&2, Tar.Wf>}:
  match vb:
    case True{}:
      WALKR.T(d, hd, h2, xs, hl, c, f, F, files, pre, off, Q, n, hn, hN, hx, hoff, hQ, ok, sn, nl, hf, hF)
    case False{}:
      WALKR(d, hd, h2, xs, hl, c, f, F, files, pre, off, Q, n, hn, hN, hx, hoff, hQ, ok, sn, nl, hf, hF)
