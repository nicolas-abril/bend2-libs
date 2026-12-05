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

# the turn at a member: its header read, its data put as a file
def TURN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.member_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hsz: {U32.to_nat(R.len(data)) == Pk.lenn(data) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), Lk.Bd(d)) == True{} : Bool}, +hok: {Tar.name_ok(name) == True{} : Bool}, +p: Nat, +files: List<&2, Tar.Wf>) -> {Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files) == Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}:
  +sz = R.len(data)
  +hln = T1.name.len(name, hs)
  +Hb = T.str_bytes(Ustar.header(name, sz))
  +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
  +DP = T.app(data, PD)
  +F = Ustar.field(100, name)
  +sF = T.str_bytes(F)
  +sH = T.str_bytes(T1.HT(F, sz))
  +eH = Equal.trans(List<&2, U32>, Hb, T.str_bytes(String.append(F, T1.HT(F, sz))), T.app(sF, sH), Equal.cong(String, List<&2, U32>, s => T.str_bytes(s), Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), T1.sb.app(F, T1.HT(F, sz)))
  +eZ = Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), T1.app.assoc(Hb, DP, Rt),
    Equal.trans(List<&2, U32>, T.app(Hb, T.app(DP, Rt)), T.app(T.app(sF, sH), T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, T.app(DP, Rt)), Hb, T.app(sF, sH), eH), T1.app.assoc(sF, sH, T.app(DP, Rt))))
  +hxH = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(sF, T.app(sH, T.app(DP, Rt)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(sF, T.app(sH, T.app(DP, Rt))), eZ))
  +pre2 = T.app(pre, Hb)
  +eX2 = Equal.trans(List<&2, U32>, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T.app(pre2, T.app(data, T.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(data, T.app(PD, Rt))), Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(Hb, T.app(data, T.app(PD, Rt))), T1.app.assoc(Hb, DP, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(Hb, l), T.app(DP, Rt), T.app(data, T.app(PD, Rt)), T1.app.assoc(data, PD, Rt)))),
    Equal.sym(List<&2, U32>, T.app(pre2, T.app(data, T.app(PD, Rt))), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T1.app.assoc(pre, Hb, T.app(data, T.app(PD, Rt)))))
  +hx2 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre2, T.app(data, T.app(PD, Rt))), hx, eX2)
  +lp2 = Equal.trans(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), Pk.lenn(Hb)), Nat.add(Pk.lenn(pre), 512n), T1.lenn.app(pre, Hb), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(Hb), 512n, T5.LHB(name, sz, hln)))
  +hst = Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(Pk.lenn(pre), 512n), Pk.lenn(pre2), T5.uadd(d, h2, off, 512, Pk.lenn(pre), 512n, hoff, {==}, hB), Equal.sym(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), 512n), lp2))
  +S = Nat.add(Pk.lenn(pre2), Pk.lenn(data))
  +eS = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Nat.add(S, Pk.lenn(T.app(PD, Rt))),
    Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(T.app(data, T.app(PD, Rt)))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), T5.lenx(xs, pre2, T.app(data, T.app(PD, Rt)), hx2),
      Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre2), z), Pk.lenn(T.app(data, T.app(PD, Rt))), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt))), T1.lenn.app(data, T.app(PD, Rt)))),
    Equal.sym(Nat, Nat.add(S, Pk.lenn(T.app(PD, Rt))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Arr.C4.Nat.add_assoc(Pk.lenn(pre2), Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))))
  +hbr = T5.pref.lt(Pk.lenn(xs), S, Pk.lenn(T.app(PD, Rt)), Lk.Bd(d), eS, hN)
  %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}}, T5.HDRM(d, hd, h2, xs, hl, pre, name, sz, T.app(DP, Rt), hxH, off, hoff, Q, hQ, n, hn, hN, hs, hM)) : {Tar.xt_turn(Tar.walk_next(1n+p, _, n, True{}, False{}), files) == Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  %Equal.sym(Tar.Go, Tar.walk_emit(True{}, True{}, False{}, p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, off, n), Tar.Go{Tar.QPut{name, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), sz}, Tar.SXPut{p, off, sz, n, True{}, False{}}}, EMIT(p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, off, n, hok)) : {Tar.xt_turn(_, files) == Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  %Equal.sym(Tar.Rb, Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, (off + 512 : U32)), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])}, DATA(d, hd, h2, xs, hl, pre2, data, T.app(PD, Rt), hx2, (off + 512 : U32), hst, sz, hsz, hbd, hbr)) : {Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.xr_put(name, _, files)} == Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  Equal.cong(List<&2, U32>, Tar.Xt, l => Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, l}, files}, False{}}}, List.reverse(&2, U32, Lk.rev_onto(data, [])), data, RVD(data))

# verbose: the header read, the member's line said
def TURNv1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.member_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hsz: {U32.to_nat(R.len(data)) == Pk.lenn(data) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), Lk.Bd(d)) == True{} : Bool}, +hok: {Tar.name_ok(name) == True{} : Bool}, +p: Nat, +files: List<&2, Tar.Wf>) -> {Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files) == Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}} : Tar.Xt}:
  +sz = R.len(data)
  +hln = T1.name.len(name, hs)
  +Hb = T.str_bytes(Ustar.header(name, sz))
  +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
  +DP = T.app(data, PD)
  +F = Ustar.field(100, name)
  +sF = T.str_bytes(F)
  +sH = T.str_bytes(T1.HT(F, sz))
  +eH = Equal.trans(List<&2, U32>, Hb, T.str_bytes(String.append(F, T1.HT(F, sz))), T.app(sF, sH), Equal.cong(String, List<&2, U32>, s => T.str_bytes(s), Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), T1.sb.app(F, T1.HT(F, sz)))
  +eZ = Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), T1.app.assoc(Hb, DP, Rt),
    Equal.trans(List<&2, U32>, T.app(Hb, T.app(DP, Rt)), T.app(T.app(sF, sH), T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, T.app(DP, Rt)), Hb, T.app(sF, sH), eH), T1.app.assoc(sF, sH, T.app(DP, Rt))))
  +hxH = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(sF, T.app(sH, T.app(DP, Rt)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(sF, T.app(sH, T.app(DP, Rt))), eZ))
  +pre2 = T.app(pre, Hb)
  +eX2 = Equal.trans(List<&2, U32>, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T.app(pre2, T.app(data, T.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(data, T.app(PD, Rt))), Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(Hb, T.app(data, T.app(PD, Rt))), T1.app.assoc(Hb, DP, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(Hb, l), T.app(DP, Rt), T.app(data, T.app(PD, Rt)), T1.app.assoc(data, PD, Rt)))),
    Equal.sym(List<&2, U32>, T.app(pre2, T.app(data, T.app(PD, Rt))), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T1.app.assoc(pre, Hb, T.app(data, T.app(PD, Rt)))))
  +hx2 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre2, T.app(data, T.app(PD, Rt))), hx, eX2)
  +lp2 = Equal.trans(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), Pk.lenn(Hb)), Nat.add(Pk.lenn(pre), 512n), T1.lenn.app(pre, Hb), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(Hb), 512n, T5.LHB(name, sz, hln)))
  +hst = Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(Pk.lenn(pre), 512n), Pk.lenn(pre2), T5.uadd(d, h2, off, 512, Pk.lenn(pre), 512n, hoff, {==}, hB), Equal.sym(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), 512n), lp2))
  +S = Nat.add(Pk.lenn(pre2), Pk.lenn(data))
  +eS = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Nat.add(S, Pk.lenn(T.app(PD, Rt))),
    Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(T.app(data, T.app(PD, Rt)))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), T5.lenx(xs, pre2, T.app(data, T.app(PD, Rt)), hx2),
      Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre2), z), Pk.lenn(T.app(data, T.app(PD, Rt))), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt))), T1.lenn.app(data, T.app(PD, Rt)))),
    Equal.sym(Nat, Nat.add(S, Pk.lenn(T.app(PD, Rt))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Arr.C4.Nat.add_assoc(Pk.lenn(pre2), Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))))
  +hbr = T5.pref.lt(Pk.lenn(xs), S, Pk.lenn(T.app(PD, Rt)), Lk.Bd(d), eS, hN)
  %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}}, T5.HDRM(d, hd, h2, xs, hl, pre, name, sz, T.app(DP, Rt), hxH, off, hoff, Q, hQ, n, hn, hN, hs, hM)) : {Tar.xt_turn(Tar.walk_next(1n+p, _, n, True{}, True{}), files) == Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}} : Tar.Xt}
  %Equal.sym(Tar.Go, Tar.walk_emit(True{}, True{}, True{}, p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, off, n), Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, sz, n, True{}, True{}}}, EMITv(p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, off, n, hok)) : {Tar.xt_turn(_, files) == Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}} : Tar.Xt}
  {==}

# then its data put as a file
def TURNv2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.member_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hsz: {U32.to_nat(R.len(data)) == Pk.lenn(data) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), Lk.Bd(d)) == True{} : Bool}, +hok: {Tar.name_ok(name) == True{} : Bool}, +p: Nat, +files: List<&2, Tar.Wf>) -> {Tar.xt_turn(Tar.step(Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.AGo{}), files) == Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}:
  +sz = R.len(data)
  +hln = T1.name.len(name, hs)
  +Hb = T.str_bytes(Ustar.header(name, sz))
  +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
  +DP = T.app(data, PD)
  +F = Ustar.field(100, name)
  +sF = T.str_bytes(F)
  +sH = T.str_bytes(T1.HT(F, sz))
  +eH = Equal.trans(List<&2, U32>, Hb, T.str_bytes(String.append(F, T1.HT(F, sz))), T.app(sF, sH), Equal.cong(String, List<&2, U32>, s => T.str_bytes(s), Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), T1.sb.app(F, T1.HT(F, sz)))
  +eZ = Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), T1.app.assoc(Hb, DP, Rt),
    Equal.trans(List<&2, U32>, T.app(Hb, T.app(DP, Rt)), T.app(T.app(sF, sH), T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, T.app(DP, Rt)), Hb, T.app(sF, sH), eH), T1.app.assoc(sF, sH, T.app(DP, Rt))))
  +hxH = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(sF, T.app(sH, T.app(DP, Rt)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(sF, T.app(sH, T.app(DP, Rt))), eZ))
  +pre2 = T.app(pre, Hb)
  +eX2 = Equal.trans(List<&2, U32>, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T.app(pre2, T.app(data, T.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(data, T.app(PD, Rt))), Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(Hb, T.app(data, T.app(PD, Rt))), T1.app.assoc(Hb, DP, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(Hb, l), T.app(DP, Rt), T.app(data, T.app(PD, Rt)), T1.app.assoc(data, PD, Rt)))),
    Equal.sym(List<&2, U32>, T.app(pre2, T.app(data, T.app(PD, Rt))), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T1.app.assoc(pre, Hb, T.app(data, T.app(PD, Rt)))))
  +hx2 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre2, T.app(data, T.app(PD, Rt))), hx, eX2)
  +lp2 = Equal.trans(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), Pk.lenn(Hb)), Nat.add(Pk.lenn(pre), 512n), T1.lenn.app(pre, Hb), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(Hb), 512n, T5.LHB(name, sz, hln)))
  +hst = Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(Pk.lenn(pre), 512n), Pk.lenn(pre2), T5.uadd(d, h2, off, 512, Pk.lenn(pre), 512n, hoff, {==}, hB), Equal.sym(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), 512n), lp2))
  +S = Nat.add(Pk.lenn(pre2), Pk.lenn(data))
  +eS = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Nat.add(S, Pk.lenn(T.app(PD, Rt))),
    Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(T.app(data, T.app(PD, Rt)))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), T5.lenx(xs, pre2, T.app(data, T.app(PD, Rt)), hx2),
      Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre2), z), Pk.lenn(T.app(data, T.app(PD, Rt))), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt))), T1.lenn.app(data, T.app(PD, Rt)))),
    Equal.sym(Nat, Nat.add(S, Pk.lenn(T.app(PD, Rt))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Arr.C4.Nat.add_assoc(Pk.lenn(pre2), Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))))
  +hbr = T5.pref.lt(Pk.lenn(xs), S, Pk.lenn(T.app(PD, Rt)), Lk.Bd(d), eS, hN)
  %Equal.sym(Tar.Rb, Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, (off + 512 : U32)), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])}, DATA(d, hd, h2, xs, hl, pre2, data, T.app(PD, Rt), hx2, (off + 512 : U32), hst, sz, hsz, hbd, hbr)) : {Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, True{}}, Tar.xr_put(name, _, files)} == Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, data}, files}, False{}}} : Tar.Xt}
  Equal.cong(List<&2, U32>, Tar.Xt, l => Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{Tar.Wf{name, l}, files}, False{}}}, List.reverse(&2, U32, Lk.rev_onto(data, [])), data, RVD(data))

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
def WALKR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, T5.Md>, f: Nat, F: Nat, +files: List<&2, Tar.Wf>, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == T.app(pre, T.archive(T5.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.members_ok(T5.mup(c)) == True{} : Bool}, +sn: {nm_ok(T5.mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.archive(T5.mup(c))), Nat.mul(f, 512n)) == True{} : Bool}, +hF: {Nat.is_lt(f, 1n+F) == True{} : Bool}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(f, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(c))) : List<&2, Tar.Wf>}:
  match c:
    case Nil{}:
      match f:
        case 0n:
          END(F, files)
        case 1n+(+p):
          %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}}, T5.HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN)) : {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(1n+p, _, n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), []) : List<&2, Tar.Wf>}
          END(F, files)
    case Con{T5.Md{+name, +data}, +t}:
      match f:
        case 0n:
          +X = Pk.lenn(T.archive(T5.mup(Con{T5.Md{name, data}, t})))
          Arr.C1.Bool.clash.ft({Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(0n, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(X, 0n), True{}, Equal.sym(Bool, Nat.is_lt(X, 0n), False{}, Arr.V.Lt.no0(X)), hf))
        case 1n+(+p):
          match F:
            case 0n:
              Arr.C1.Bool.clash.ft({Tar.xt_go(0n, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Arr.V.Lt.no0(p)), hF))
            case 1n+(+G):
              +sz = R.len(data)
              +L = Pk.lenn(pre)
              +B = Lk.Bd(d)
              +MB = T.member_bytes(name, data)
              +Rt = T.archive(T5.mup(t))
              +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
              +ld = Pk.lenn(data)
              +lp = Pk.lenn(PD)
              +hs = Arr.BP.and.l(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(T5.mup(t)), ok))
              +hbd = Arr.BP.and.r(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(T5.mup(t)), ok))
              +okt = Arr.BP.and.r(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(T5.mup(t)), ok)
              +hok = Arr.BP.and.l(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
              +snt = Arr.BP.and.r(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
              +hln = T1.name.len(name, hs)
              +Y = Nat.add(ld, lp)
              +eM = Equal.trans(Nat, Pk.lenn(T.app(MB, Rt)), Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), T1.lenn.app(MB, Rt),
                Equal.trans(Nat, Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(Nat.add(512n, Y), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(Rt)), Pk.lenn(MB), Nat.add(512n, Y), T5.LMB(name, data, hln)), Arr.C4.Nat.add_assoc(512n, Y, Pk.lenn(Rt))))
              +Z5 = Nat.add(Y, Pk.lenn(Rt))
              +eN = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, Nat.add(512n, Z5)), Nat.add(L, 1n+Nat.add(512n, Z5)),
                Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, Nat.add(512n, Z5)), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(T.app(MB, Rt))), Nat.add(L, Nat.add(512n, Z5)), T5.lenx(xs, pre, T.app(MB, Rt), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Z5), eM))),
                Equal.sym(Nat, Nat.add(L, 1n+Nat.add(512n, Z5)), 1n+Nat.add(L, Nat.add(512n, Z5)), Arr.C4.Nat.add_succ(L, Nat.add(512n, Z5))))
              +hM = T2.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+Nat.add(512n, Z5)), eN, T5.lt.addl(L, 512n, 1n+Nat.add(512n, Z5), T4.le.addr(512n, Z5)))
              +hB = T5.ltB(Nat.add(L, 512n), Pk.lenn(xs), B, hM, Pk.lt.pred(Pk.lenn(xs), B, hN))
              +pre1 = T.app(pre, MB)
              +hx1 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(MB, Rt)), T.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, T.app(pre1, Rt), T.app(pre, T.app(MB, Rt)), T1.app.assoc(pre, MB, Rt)))
              +lpre1 = Equal.trans(Nat, Pk.lenn(pre1), Nat.add(L, Pk.lenn(MB)), Nat.add(L, Nat.add(512n, Y)), T1.lenn.app(pre, MB), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(MB), Nat.add(512n, Y), T5.LMB(name, data, hln)))
              +hp1 = T5.pref.lt(Pk.lenn(xs), Pk.lenn(pre1), Pk.lenn(Rt), B, T5.lenx(xs, pre1, Rt, hx1), hN)
              +S1 = Nat.add(L, 512n)
              +S2 = Nat.add(S1, ld)
              +S3 = Nat.add(S2, lp)
              +e3 = Equal.trans(Nat, S3, Nat.add(S1, Y), Nat.add(L, Nat.add(512n, Y)), Arr.C4.Nat.add_assoc(S1, ld, lp), Arr.C4.Nat.add_assoc(L, 512n, Y))
              +e3p = Equal.trans(Nat, S3, Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), e3, Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1))
              +hS3 = T2.lt.sub(S3, Pk.lenn(pre1), B, e3p, hp1)
              +hS2 = T5.ltB(S2, S3, B, T4.le.addr(S2, lp), hS3)
              +hld = T5.ltB(ld, S2, B, T2.le.addl(S1, ld), hS2)
              +hsz = T2.len.v(data, d, h2, hld)
              +u1 = T5.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB)
              +u2 = T5.uadd(d, h2, (off + 512 : U32), sz, S1, ld, u1, hsz, hS2)
              +u3 = T5.uadd(d, h2, (off + 512 + sz : U32), Ustar.padding(sz), S2, lp, u2, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz)))), hS3)
              +hoff1 = Equal.trans(Nat, U32.to_nat((off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)), S3, Pk.lenn(pre1), u3, e3p)
              +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))
              +Q1 = Nat.add(Q, Nat.add(128n, Pk.q4(Xp)))
              +eXp = T5.uaeq(sz, Ustar.padding(sz), ld, lp, hsz, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz)))))
              +hQ1 = Equal.trans(Nat, Nat.double(Nat.double(Q1)), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), T2.DDA(Q, Nat.add(128n, Pk.q4(Xp))),
                Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.double(Nat.double(Q)), L, hQ),
                  Equal.trans(Nat, Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp)))), Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp)))), T2.DDA(128n, Pk.q4(Xp))),
                    Equal.trans(Nat, Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, Nat.add(512n, z)), Nat.double(Nat.double(Pk.q4(Xp))), Y, Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Y, T5.PADq(sz), eXp)),
                      Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1)))))
              +hf1a = T2.lt.sub(Nat.add(512n, Z5), Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n)), Equal.sym(Nat, Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Z5), eM), hf)
              +hf1 = T5.ltB(Pk.lenn(Rt), Z5, Nat.mul(p, 512n), T2.le.addl(Y, Pk.lenn(Rt)), T5.lt.addl.inv(512n, Z5, Nat.mul(p, 512n), hf1a))
              +nx = (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)
              +W : Tar.Wf = Tar.Wf{name, data}
              Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(1n+G, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files)), Tar.xt_go(1n+G, Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}), wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))),
                Equal.cong(Tar.Xt, List<&2, Tar.Wf>, x => Tar.xt_go(1n+G, x), Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, False{}), files), Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, False{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}, TURN(d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hs, hbd, hM, hsz, hB, hok, p, files)),
                Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(G, Tar.xt_turn(Tar.walk_next(p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nx, n), n, True{}, False{}), Con{W, files})), wcat(List.reverse(&2, Tar.Wf, Con{W, files}), wfs(T5.mup(t))), wcat(List.reverse(&2, Tar.Wf, files), Con{W, wfs(T5.mup(t))}),
                  WALKR(d, hd, h2, xs, hl, t, p, G, Con{W, files}, pre1, nx, Q1, n, hn, hN, hx1, hoff1, hQ1, okt, snt, hf1, hF),
                  wstep(files, W, wfs(T5.mup(t)))))

# verbose: two turns a member
def WALKR.T(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, T5.Md>, f: Nat, F: Nat, +files: List<&2, Tar.Wf>, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == T.app(pre, T.archive(T5.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.members_ok(T5.mup(c)) == True{} : Bool}, +sn: {nm_ok(T5.mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.archive(T5.mup(c))), Nat.mul(f, 512n)) == True{} : Bool}, +hF: {Nat.is_lt(Nat.double(f), 1n+F) == True{} : Bool}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(f, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(c))) : List<&2, Tar.Wf>}:
  match c:
    case Nil{}:
      match f:
        case 0n:
          END(F, files)
        case 1n+(+p):
          %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}}, T5.HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN)) : {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(1n+p, _, n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), []) : List<&2, Tar.Wf>}
          END(F, files)
    case Con{T5.Md{+name, +data}, +t}:
      match f:
        case 0n:
          +X = Pk.lenn(T.archive(T5.mup(Con{T5.Md{name, data}, t})))
          Arr.C1.Bool.clash.ft({Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(0n, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(X, 0n), True{}, Equal.sym(Bool, Nat.is_lt(X, 0n), False{}, Arr.V.Lt.no0(X)), hf))
        case 1n+(+p):
          match F:
            case 0n:
              Arr.C1.Bool.clash.ft({Tar.xt_go(0n, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(1n+Nat.double(p), 0n), True{}, Equal.sym(Bool, Nat.is_lt(1n+Nat.double(p), 0n), False{}, Arr.V.Lt.no0(1n+Nat.double(p))), hF))
            case 1n+(+G):
              match G:
                case 0n:
                  Arr.C1.Bool.clash.ft({Tar.xt_go(1n+0n, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))) : List<&2, Tar.Wf>}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.double(p), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(p), 0n), False{}, Arr.V.Lt.no0(Nat.double(p))), hF))
                case 1n+(+G2):
                  +sz = R.len(data)
                  +L = Pk.lenn(pre)
                  +B = Lk.Bd(d)
                  +MB = T.member_bytes(name, data)
                  +Rt = T.archive(T5.mup(t))
                  +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
                  +ld = Pk.lenn(data)
                  +lp = Pk.lenn(PD)
                  +hs = Arr.BP.and.l(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(T5.mup(t)), ok))
                  +hbd = Arr.BP.and.r(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(T5.mup(t)), ok))
                  +okt = Arr.BP.and.r(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(T5.mup(t)), ok)
                  +hok = Arr.BP.and.l(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
                  +snt = Arr.BP.and.r(Tar.name_ok(name), nm_ok(T5.mup(t)), sn)
                  +hln = T1.name.len(name, hs)
                  +Y = Nat.add(ld, lp)
                  +eM = Equal.trans(Nat, Pk.lenn(T.app(MB, Rt)), Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), T1.lenn.app(MB, Rt),
                    Equal.trans(Nat, Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(Nat.add(512n, Y), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(Rt)), Pk.lenn(MB), Nat.add(512n, Y), T5.LMB(name, data, hln)), Arr.C4.Nat.add_assoc(512n, Y, Pk.lenn(Rt))))
                  +Z5 = Nat.add(Y, Pk.lenn(Rt))
                  +eN = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, Nat.add(512n, Z5)), Nat.add(L, 1n+Nat.add(512n, Z5)),
                    Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, Nat.add(512n, Z5)), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(T.app(MB, Rt))), Nat.add(L, Nat.add(512n, Z5)), T5.lenx(xs, pre, T.app(MB, Rt), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Z5), eM))),
                    Equal.sym(Nat, Nat.add(L, 1n+Nat.add(512n, Z5)), 1n+Nat.add(L, Nat.add(512n, Z5)), Arr.C4.Nat.add_succ(L, Nat.add(512n, Z5))))
                  +hM = T2.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+Nat.add(512n, Z5)), eN, T5.lt.addl(L, 512n, 1n+Nat.add(512n, Z5), T4.le.addr(512n, Z5)))
                  +hB = T5.ltB(Nat.add(L, 512n), Pk.lenn(xs), B, hM, Pk.lt.pred(Pk.lenn(xs), B, hN))
                  +pre1 = T.app(pre, MB)
                  +hx1 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(MB, Rt)), T.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, T.app(pre1, Rt), T.app(pre, T.app(MB, Rt)), T1.app.assoc(pre, MB, Rt)))
                  +lpre1 = Equal.trans(Nat, Pk.lenn(pre1), Nat.add(L, Pk.lenn(MB)), Nat.add(L, Nat.add(512n, Y)), T1.lenn.app(pre, MB), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(MB), Nat.add(512n, Y), T5.LMB(name, data, hln)))
                  +hp1 = T5.pref.lt(Pk.lenn(xs), Pk.lenn(pre1), Pk.lenn(Rt), B, T5.lenx(xs, pre1, Rt, hx1), hN)
                  +S1 = Nat.add(L, 512n)
                  +S2 = Nat.add(S1, ld)
                  +S3 = Nat.add(S2, lp)
                  +e3 = Equal.trans(Nat, S3, Nat.add(S1, Y), Nat.add(L, Nat.add(512n, Y)), Arr.C4.Nat.add_assoc(S1, ld, lp), Arr.C4.Nat.add_assoc(L, 512n, Y))
                  +e3p = Equal.trans(Nat, S3, Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), e3, Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1))
                  +hS3 = T2.lt.sub(S3, Pk.lenn(pre1), B, e3p, hp1)
                  +hS2 = T5.ltB(S2, S3, B, T4.le.addr(S2, lp), hS3)
                  +hld = T5.ltB(ld, S2, B, T2.le.addl(S1, ld), hS2)
                  +hsz = T2.len.v(data, d, h2, hld)
                  +u1 = T5.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB)
                  +u2 = T5.uadd(d, h2, (off + 512 : U32), sz, S1, ld, u1, hsz, hS2)
                  +u3 = T5.uadd(d, h2, (off + 512 + sz : U32), Ustar.padding(sz), S2, lp, u2, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz)))), hS3)
                  +hoff1 = Equal.trans(Nat, U32.to_nat((off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)), S3, Pk.lenn(pre1), u3, e3p)
                  +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))
                  +Q1 = Nat.add(Q, Nat.add(128n, Pk.q4(Xp)))
                  +eXp = T5.uaeq(sz, Ustar.padding(sz), ld, lp, hsz, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz)))))
                  +hQ1 = Equal.trans(Nat, Nat.double(Nat.double(Q1)), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), T2.DDA(Q, Nat.add(128n, Pk.q4(Xp))),
                    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.double(Nat.double(Q)), L, hQ),
                      Equal.trans(Nat, Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp)))), Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp)))), T2.DDA(128n, Pk.q4(Xp))),
                        Equal.trans(Nat, Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, Nat.add(512n, z)), Nat.double(Nat.double(Pk.q4(Xp))), Y, Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Y, T5.PADq(sz), eXp)),
                          Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1)))))
                  +hf1a = T2.lt.sub(Nat.add(512n, Z5), Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n)), Equal.sym(Nat, Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Z5), eM), hf)
                  +hf1 = T5.ltB(Pk.lenn(Rt), Z5, Nat.mul(p, 512n), T2.le.addl(Y, Pk.lenn(Rt)), T5.lt.addl.inv(512n, Z5, Nat.mul(p, 512n), hf1a))
                  +nx = (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)
                  +W : Tar.Wf = Tar.Wf{name, data}
                  Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(2n+G2, Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files)), Tar.xt_go(2n+G2, Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}}), wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))),
                    Equal.cong(Tar.Xt, List<&2, Tar.Wf>, x => Tar.xt_go(2n+G2, x), Tar.xt_turn(Tar.walk_next(1n+p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, True{}), files), Tar.Xt{Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AGo{}, files, False{}}}, TURNv1(d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hs, hbd, hM, hsz, hB, hok, p, files)),
                    Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(1n+G2, Tar.xt_turn(Tar.step(Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.AGo{}), files)), Tar.xt_go(1n+G2, Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}), wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(Con{T5.Md{name, data}, t}))),
                      Equal.cong(Tar.Xt, List<&2, Tar.Wf>, x => Tar.xt_go(1n+G2, x), Tar.xt_turn(Tar.step(Tar.SXSay{p, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, off, R.len(data), n, True{}, True{}}, Tar.AGo{}), files), Tar.Xt{Tar.SXPut{p, off, R.len(data), n, True{}, True{}}, Tar.Xr{Tar.AArr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))}, Con{W, files}, False{}}}, TURNv2(d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hs, hbd, hM, hsz, hB, hok, p, files)),
                      Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(G2, Tar.xt_turn(Tar.walk_next(p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nx, n), n, True{}, True{}), Con{W, files})), wcat(List.reverse(&2, Tar.Wf, Con{W, files}), wfs(T5.mup(t))), wcat(List.reverse(&2, Tar.Wf, files), Con{W, wfs(T5.mup(t))}),
                        WALKR.T(d, hd, h2, xs, hl, t, p, G2, Con{W, files}, pre1, nx, Q1, n, hn, hN, hx1, hoff1, hQ1, okt, snt, hf1, hF),
                        wstep(files, W, wfs(T5.mup(t))))))

# the walk's turns: a member each, two when verbose
def wf(+vb: Bool, f: Nat) -> Nat:
  match vb:
    case True{}:
      Nat.double(f)
    case False{}:
      f

# tar x's walk, verbose or not
def WALKRv(+vb: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, T5.Md>, f: Nat, F: Nat, +files: List<&2, Tar.Wf>, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == T.app(pre, T.archive(T5.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.members_ok(T5.mup(c)) == True{} : Bool}, +sn: {nm_ok(T5.mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.archive(T5.mup(c))), Nat.mul(f, 512n)) == True{} : Bool}, +hF: {Nat.is_lt(wf(vb, f), 1n+F) == True{} : Bool}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_next(f, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n, True{}, vb), files)) == wcat(List.reverse(&2, Tar.Wf, files), wfs(T5.mup(c))) : List<&2, Tar.Wf>}:
  match vb:
    case True{}:
      WALKR.T(d, hd, h2, xs, hl, c, f, F, files, pre, off, Q, n, hn, hN, hx, hoff, hQ, ok, sn, hf, hF)
    case False{}:
      WALKR(d, hd, h2, xs, hl, c, f, F, files, pre, off, Q, n, hn, hN, hx, hoff, hQ, ok, sn, hf, hF)
