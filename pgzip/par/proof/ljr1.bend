# ja_loop and ch_res over a run of regions (PAR-PLAN.md 10, JR1 over
# ja_loop): good regions hs (lft's gsx, records Hr) taken in turn, each
# by its step (lhit3's JR1) with the flag left True, then the last one with
# the flag False, or a region that misses, or none; after that every
# region goes to the rest (LOOPF). ch_res then takes over the jobs of the
# regions in order (lja's TREE): jalln, a jrv (lhit1) for each region.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lja.bend as Lj
import ./lhit1.bend as Lh1
import ./lft.bend as Lft

# Regions and their jobs
# ----------------------

# a region's jobs: its chunks' jl (latest first), its last jx
type Rg is Data:
  Rg{jl: List<&2, Lj.Jm>, jx: Lj.Jm}

# the jobs of the regions rs (latest first), latest first, as ja_loop
# keeps them
def acc(+rs: List<&2, Rg>) -> List<&2, Lj.Jm>:
  match rs:
    case Nil{}:
      []
    case Con{Rg{+jl, +jx}, +t}:
      Con{jx, Lj.lap(jl, acc(t))}

# the jobs of the regions rs (latest first) done, in order, before tail
def jalln(+z: List<&2, U32>, +rs: List<&2, Rg>, tail: List<&1, C.Jr>) -> List<&1, C.Jr>:
  match rs:
    case Nil{}:
      tail
    case Con{Rg{+jl, +jx}, +t}:
      jalln(z, t, Lh1.jrv(z, Con{jx, jl}, tail))

def RVL(+a: List<&2, Lj.Jm>, +b: List<&2, Lj.Jm>, +L: List<&2, Lj.Jm>) -> {Lh1.rvo(Lj.lap(a, b), L) == Lh1.rvo(b, Lh1.rvo(a, L)) : List<&2, Lj.Jm>}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      RVL(r, b, Con{j, L})

# Exported: the jobs in order are the regions' in order
def JAL(+z: List<&2, U32>, +rs: List<&2, Rg>, +L: List<&2, Lj.Jm>) -> {Lj.jrs(z, Lh1.rvo(acc(rs), L)) == jalln(z, rs, Lj.jrs(z, L)) : List<&1, C.Jr>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Rg{+jl, +jx}, +t}:
      Equal.trans(List<&1, C.Jr>, Lj.jrs(z, Lh1.rvo(Lj.lap(jl, acc(t)), Con{jx, L})), Lj.jrs(z, Lh1.rvo(acc(t), Lh1.rvo(jl, Con{jx, L}))), jalln(z, t, Lh1.jrv(z, Con{jx, jl}, Lj.jrs(z, L))),
        Equal.cong(List<&2, Lj.Jm>, List<&1, C.Jr>, l => Lj.jrs(z, l), Lh1.rvo(Lj.lap(jl, acc(t)), Con{jx, L}), Lh1.rvo(acc(t), Lh1.rvo(jl, Con{jx, L})), RVL(jl, acc(t), Con{jx, L})),
        Equal.trans(List<&1, C.Jr>, Lj.jrs(z, Lh1.rvo(acc(t), Lh1.rvo(jl, Con{jx, L}))), jalln(z, t, Lj.jrs(z, Lh1.rvo(jl, Con{jx, L}))), jalln(z, t, Lh1.jrv(z, Con{jx, jl}, Lj.jrs(z, L))),
          JAL(z, t, Lh1.rvo(jl, Con{jx, L})),
          Equal.cong(List<&1, C.Jr>, List<&1, C.Jr>, l => jalln(z, t, l), Lj.jrs(z, Lh1.rvo(jl, Con{jx, L})), Lh1.jrv(z, jl, Lj.jrs(z, Con{jx, L})), Equal.sym(List<&1, C.Jr>, Lh1.jrv(z, jl, Lj.jrs(z, Con{jx, L})), Lj.jrs(z, Lh1.rvo(jl, Con{jx, L})), Lh1.JRV(z, jl, Con{jx, L})))))

# the trees reversed are the jobs reversed
def RVJ(+z: List<&2, U32>, +a: List<&2, Lj.Jm>, +b: List<&2, Lj.Jm>) -> {List.reverse.go(&1, C.Jt, Lj.jts(z, Lj.ones(a)), Lj.jts(z, Lj.ones(b))) == Lj.jts(z, Lj.ones(Lh1.rvo(a, b))) : List<&1, C.Jt>}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      RVJ(z, r, Con{j, b})

def LVO(+L: List<&2, Lj.Jm>) -> {Lj.lvl(Lj.ones(L)) == L : List<&2, Lj.Jm>}:
  match L:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      Equal.cong(List<&2, Lj.Jm>, List<&2, Lj.Jm>, l => Con{j, l}, Lj.lvl(Lj.ones(r)), r, LVO(r))

# the jobs ch_res takes over
def JLS(+z: List<&2, U32>, +rs: List<&2, Rg>, +e32: Nat, +h32: {e32 == 32n : Nat}, +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(acc(rs), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool})
    -> {C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(rs)))))), []) == jalln(z, rs, []) : List<&1, C.Jr>}:
  +ts = Lj.ones(Lh1.rvo(acc(rs), []))
  Equal.trans(List<&1, C.Jr>, C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(rs)))))), []), C.ju_list(C.res_tree(C.jt_tree(32n, Lj.jts(z, ts))), []), jalln(z, rs, []),
    Equal.cong(List<&1, C.Jt>, List<&1, C.Jr>, l => C.ju_list(C.res_tree(C.jt_tree(32n, l)), []), List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(rs)))), Lj.jts(z, ts), RVJ(z, acc(rs), [])),
    Equal.trans(List<&1, C.Jr>, C.ju_list(C.res_tree(C.jt_tree(32n, Lj.jts(z, ts))), []), Lj.jrs(z, Lj.lvl(ts)), jalln(z, rs, []),
      Lj.TREE(32n, z, ts, (%h32 : {Nat.is_lt(Lj.lnm(ts), 1n+Arr.AR.P2(_)) == True{} : Bool}; hn)),
      Equal.trans(List<&1, C.Jr>, Lj.jrs(z, Lj.lvl(ts)), Lj.jrs(z, Lh1.rvo(acc(rs), [])), jalln(z, rs, []),
        Equal.cong(List<&2, Lj.Jm>, List<&1, C.Jr>, l => Lj.jrs(z, l), Lj.lvl(ts), Lh1.rvo(acc(rs), []), LVO(Lh1.rvo(acc(rs), []))),
        JAL(z, rs, []))))

# Exported: ch_res after the regions rs: their jobs taken over in order
def CHR(+z: List<&2, U32>, +rs: List<&2, Rg>, -w: Array<U32>, +key: U32, -hd: Bool, -rest: List<&1, C.Sx>, -c: C.Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat,
    +e32: Nat, +h32: {e32 == 32n : Nat}, +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(acc(rs), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool})
    -> {C.ch_res(C.Ja{Lj.jts(z, Lj.ones(acc(rs))), w, key, hd, rest}, c, base, fuel, lim, e) == C.cr_of(C.ac_list(jalln(z, rs, []), C.Cb{c, base}, e, True{}, fuel, lim, key), List.reverse(&1, C.Sx, rest)) : C.Cr}:
  Equal.cong(List<&1, C.Jr>, C.Cr, l => C.cr_of(C.ac_list(l, C.Cb{c, base}, e, True{}, fuel, lim, key), List.reverse(&1, C.Sx, rest)), C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(rs)))))), []), jalln(z, rs, []), JLS(z, rs, e32, h32, hn))

# The loop
# --------

# Exported: with the flag False, every region goes to the rest
def STF(s: C.Sx, -js: List<&1, C.Jt>, -w: Array<U32>, +key: U32, -rest: List<&1, C.Sx>) -> {C.ja_step(s, C.Ja{js, w, key, False{}, rest}) == C.Ja{js, w, key, False{}, Con{s, rest}} : C.Ja}:
  match s:
    case C.SNone{v}:
      {==}
    case C.SOn{+stop}:
      {==}
    case C.SGot{v, x, +k}:
      {==}

def LOOPF(xs: List<&1, C.Sx>, -js: List<&1, C.Jt>, -w: Array<U32>, +key: U32, -rest: List<&1, C.Sx>) -> {C.ja_loop(xs, C.Ja{js, w, key, False{}, rest}) == C.Ja{js, w, key, False{}, List.reverse.go(&1, C.Sx, xs, rest)} : C.Ja}:
  match xs:
    case Nil{}:
      {==}
    case Con{s, t}:
      Equal.trans(C.Ja, C.ja_loop(t, C.ja_step(s, C.Ja{js, w, key, False{}, rest})), C.ja_loop(t, C.Ja{js, w, key, False{}, Con{s, rest}}), C.Ja{js, w, key, False{}, List.reverse.go(&1, C.Sx, t, Con{s, rest})},
        Equal.cong(C.Ja, C.Ja, a => C.ja_loop(t, a), C.ja_step(s, C.Ja{js, w, key, False{}, rest}), C.Ja{js, w, key, False{}, Con{s, rest}}, STF(s, js, w, key, rest)),
        LOOPF(t, js, w, key, Con{s, rest}))

# whether a region would be taken at key
def hitk(s: C.Sx, +key: U32) -> Bool:
  match s:
    case C.SNone{v}:
      False{}
    case C.SOn{+stop}:
      False{}
    case C.SGot{v, x, +k}:
      U32.is_eq(k, key)

# Exported: a region not taken puts the flag down
def MISS(s: C.Sx, -js: List<&1, C.Jt>, -w: Array<U32>, +key: U32, +hd: Bool, -rest: List<&1, C.Sx>, +h: {Bool.and(hd, hitk(s, key)) == False{} : Bool}) -> {C.ja_step(s, C.Ja{js, w, key, hd, rest}) == C.Ja{js, w, key, False{}, Con{s, rest}} : C.Ja}:
  match s:
    case C.SNone{v}:
      {==}
    case C.SOn{+stop}:
      {==}
    case C.SGot{v, x, +k}:
      %Equal.sym(Bool, Bool.and(hd, U32.is_eq(k, key)), False{}, h) : {C.ja_got(_, v, x, k, js, w, key, rest) == C.Ja{js, w, key, False{}, Con{C.SGot{v, x, k}, rest}} : C.Ja}
      {==}

# a good region, as a record
type Hr is Data:
  Hr{x: Lg1.Xd, I: Nat, N: Nat, n: U32, d: Nat, ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, vn: U32, inb: U32, eof: Bool, vs: U32, kk: U32}

def hsx(+z: List<&2, U32>, +h: Hr) -> C.Sx:
  match h:
    case Hr{+x, +I, +N, +n, +d, +ks, +ms, +vn, +inb, +eof, +vs, +kk}:
      Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, kk)

# the regions hs, then suf
def hsxs(+z: List<&2, U32>, +hs: List<&2, Hr>, suf: List<&1, C.Sx>) -> List<&1, C.Sx>:
  match hs:
    case Nil{}:
      suf
    case Con{+h, +t}:
      Con{hsx(z, h), hsxs(z, t, suf)}

# the regions hs taken in turn from the jobs of rs0, table T0, key key0,
# each leaving the flag True: then the jobs of rs, T, key
type HT<-z: List<&2, U32>, -hs: List<&2, Hr>, -rs0: List<&2, Rg>, -T0: Arr.D.BT, -key0: U32, -rs: List<&2, Rg>, -T: Arr.D.BT, -key: U32> is Data:
  H0{e1: {hs == [] : List<&2, Hr>}, e2: {rs == rs0 : List<&2, Rg>}, e3: {T == T0 : Arr.D.BT}, e4: {key == key0 : U32}}
  H1{h: Hr, hs1: List<&2, Hr>, jl: List<&2, Lj.Jm>, jx: Lj.Jm, T1: Arr.D.BT, key1: U32, e1: {hs == Con{h, hs1} : List<&2, Hr>},
     es: {C.ja_step(hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, True{}, []} : C.Ja},
     pv: HT<z, hs1, Con{Rg{jl, jx}, rs0}, T1, key1, rs, T, key>}

def HTZ(-z: List<&2, U32>, -hs: List<&2, Hr>, -rs0: List<&2, Rg>, -T0: Arr.D.BT, -key0: U32, -rs: List<&2, Rg>, -T: Arr.D.BT, -key: U32, j: HT<z, hs, rs0, T0, key0, rs, T, key>) -> Nat:
  match j:
    case H0{+e1, +e2, +e3, +e4}:
      0n
    case H1{+h, +hs1, +jl, +jx, +T1, +key1, +e1, +es, +pv}:
      1n+HTZ(z, hs1, Con{Rg{jl, jx}, rs0}, T1, key1, rs, T, key, pv)

def JLOOP.f(fu: Nat, +z: List<&2, U32>, +hs: List<&2, Hr>, +rs0: List<&2, Rg>, +T0: Arr.D.BT, +key0: U32, +rs: List<&2, Rg>, +T: Arr.D.BT, +key: U32, -suf: List<&1, C.Sx>, +j: HT<z, hs, rs0, T0, key0, rs, T, key>, +hf: {Nat.is_lt(HTZ(z, hs, rs0, T0, key0, rs, T, key, j), fu) == True{} : Bool})
    -> {C.ja_loop(hsxs(z, hs, suf), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}) : C.Ja}:
  match fu j:
    case 0n j:
      Nt.lt0.no({C.ja_loop(hsxs(z, hs, suf), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}) : C.Ja}, HTZ(z, hs, rs0, T0, key0, rs, T, key, j), hf)
    case 1n+(+u) H0{+e1, +e2, +e3, +e4}:
      %Equal.sym(List<&2, Hr>, hs, [], e1) : {C.ja_loop(hsxs(z, _, suf), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}) : C.Ja}
      %Equal.sym(List<&2, Rg>, rs, rs0, e2) : {C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(_))), Arr.AR.toArr(T), key, True{}, []}) : C.Ja}
      %Equal.sym(Arr.D.BT, T, T0, e3) : {C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(_), key, True{}, []}) : C.Ja}
      %Equal.sym(U32, key, key0, e4) : {C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), _, True{}, []}) : C.Ja}
      {==}
    case 1n+(+u) H1{+h, +hs1, +jl, +jx, +T1, +key1, +e1, +es, +pv}:
      %Equal.sym(List<&2, Hr>, hs, Con{h, hs1}, e1) : {C.ja_loop(hsxs(z, _, suf), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}) : C.Ja}
      Equal.trans(C.Ja, C.ja_loop(hsxs(z, hs1, suf), C.ja_step(hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []})), C.ja_loop(hsxs(z, hs1, suf), C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, True{}, []}), C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}),
        Equal.cong(C.Ja, C.Ja, a => C.ja_loop(hsxs(z, hs1, suf), a), C.ja_step(hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, True{}, []}, es),
        JLOOP.f(u, z, hs1, Con{Rg{jl, jx}, rs0}, T1, key1, rs, T, key, suf, pv, hf))

# Exported: the good regions hs, each leaving the flag True, then suf
def JLOOP(+z: List<&2, U32>, +hs: List<&2, Hr>, +rs0: List<&2, Rg>, +T0: Arr.D.BT, +key0: U32, +rs: List<&2, Rg>, +T: Arr.D.BT, +key: U32, -suf: List<&1, C.Sx>, +j: HT<z, hs, rs0, T0, key0, rs, T, key>)
    -> {C.ja_loop(hsxs(z, hs, suf), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}) == C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}) : C.Ja}:
  +m = HTZ(z, hs, rs0, T0, key0, rs, T, key, j)
  JLOOP.f(1n+m, z, hs, rs0, T0, key0, rs, T, key, suf, j, Nt.lt.self(m))

# Exported: ch_res after the loop with the flag False: the jobs as they
# were, and the regions xs after the rest ac, in order
def CLF(xs: List<&1, C.Sx>, -js: List<&1, C.Jt>, -w: Array<U32>, +key: U32, -ac: List<&1, C.Sx>, -c: C.Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat)
    -> {C.ch_res(C.ja_loop(xs, C.Ja{js, w, key, False{}, ac}), c, base, fuel, lim, e) == C.cr_of(C.ac_list(C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, js))), []), C.Cb{c, base}, e, True{}, fuel, lim, key), List.reverse.go(&1, C.Sx, ac, xs)) : C.Cr}:
  match xs:
    case Nil{}:
      {==}
    case Con{s, t}:
      Equal.trans(C.Cr, C.ch_res(C.ja_loop(t, C.ja_step(s, C.Ja{js, w, key, False{}, ac})), c, base, fuel, lim, e), C.ch_res(C.ja_loop(t, C.Ja{js, w, key, False{}, Con{s, ac}}), c, base, fuel, lim, e), C.cr_of(C.ac_list(C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, js))), []), C.Cb{c, base}, e, True{}, fuel, lim, key), List.reverse.go(&1, C.Sx, Con{s, ac}, t)),
        Equal.cong(C.Ja, C.Cr, a => C.ch_res(C.ja_loop(t, a), c, base, fuel, lim, e), C.ja_step(s, C.Ja{js, w, key, False{}, ac}), C.Ja{js, w, key, False{}, Con{s, ac}}, STF(s, js, w, key, ac)),
        CLF(t, js, w, key, Con{s, ac}, c, base, fuel, lim, e))

# The run's ends
# --------------

# Exported: the good regions hs, then one that is not taken (s), then suf:
# ch_res takes over the jobs of rs, and the regions from s on are the rest
def RUNM(+z: List<&2, U32>, +hs: List<&2, Hr>, +rs0: List<&2, Rg>, +T0: Arr.D.BT, +key0: U32, +rs: List<&2, Rg>, +T: Arr.D.BT, +key: U32, s: C.Sx, suf: List<&1, C.Sx>, +j: HT<z, hs, rs0, T0, key0, rs, T, key>,
    +h: {Bool.and(True{}, hitk(s, key)) == False{} : Bool}, -c: C.Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat, +e32: Nat, +h32: {e32 == 32n : Nat}, +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(acc(rs), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool})
    -> {C.ch_res(C.ja_loop(hsxs(z, hs, Con{s, suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), c, base, fuel, lim, e) == C.cr_of(C.ac_list(jalln(z, rs, []), C.Cb{c, base}, e, True{}, fuel, lim, key), Con{s, suf}) : C.Cr}:
  Equal.trans(C.Cr, C.ch_res(C.ja_loop(hsxs(z, hs, Con{s, suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), c, base, fuel, lim, e), C.ch_res(C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, False{}, [s]}), c, base, fuel, lim, e), C.cr_of(C.ac_list(jalln(z, rs, []), C.Cb{c, base}, e, True{}, fuel, lim, key), Con{s, suf}),
    Equal.cong(C.Ja, C.Cr, a => C.ch_res(a, c, base, fuel, lim, e), C.ja_loop(hsxs(z, hs, Con{s, suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, False{}, [s]}),
      Equal.trans(C.Ja, C.ja_loop(hsxs(z, hs, Con{s, suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), C.ja_loop(suf, C.ja_step(s, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []})), C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, False{}, [s]}),
        JLOOP(z, hs, rs0, T0, key0, rs, T, key, Con{s, suf}, j),
        Equal.cong(C.Ja, C.Ja, a => C.ja_loop(suf, a), C.ja_step(s, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, False{}, [s]}, MISS(s, Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, [], h)))),
    Equal.trans(C.Cr, C.ch_res(C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, False{}, [s]}), c, base, fuel, lim, e), C.cr_of(C.ac_list(C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(rs)))))), []), C.Cb{c, base}, e, True{}, fuel, lim, key), Con{s, suf}), C.cr_of(C.ac_list(jalln(z, rs, []), C.Cb{c, base}, e, True{}, fuel, lim, key), Con{s, suf}),
      CLF(suf, Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, [s], c, base, fuel, lim, e),
      Equal.cong(List<&1, C.Jr>, C.Cr, l => C.cr_of(C.ac_list(l, C.Cb{c, base}, e, True{}, fuel, lim, key), Con{s, suf}), C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(rs)))))), []), jalln(z, rs, []), JLS(z, rs, e32, h32, hn))))

# Exported: the good regions hs, then the last one taken, hl, that leaves
# the flag False (its jobs Rg{jl, jx}, the next key key2), then suf: ch_res
# takes over the jobs of all, and suf is the rest
def RUNL(+z: List<&2, U32>, +hs: List<&2, Hr>, +rs0: List<&2, Rg>, +T0: Arr.D.BT, +key0: U32, +rs: List<&2, Rg>, +T: Arr.D.BT, +key: U32, +hl: Hr, suf: List<&1, C.Sx>, +j: HT<z, hs, rs0, T0, key0, rs, T, key>,
    +jl: List<&2, Lj.Jm>, +jx: Lj.Jm, +T2: Arr.D.BT, +key2: U32,
    +es: {C.ja_step(hsx(z, hl), C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs}))), Arr.AR.toArr(T2), key2, False{}, []} : C.Ja},
    -c: C.Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat, +e32: Nat, +h32: {e32 == 32n : Nat}, +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(acc(Con{Rg{jl, jx}, rs}), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool})
    -> {C.ch_res(C.ja_loop(hsxs(z, hs, Con{hsx(z, hl), suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), c, base, fuel, lim, e) == C.cr_of(C.ac_list(jalln(z, Con{Rg{jl, jx}, rs}, []), C.Cb{c, base}, e, True{}, fuel, lim, key2), suf) : C.Cr}:
  Equal.trans(C.Cr, C.ch_res(C.ja_loop(hsxs(z, hs, Con{hsx(z, hl), suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), c, base, fuel, lim, e), C.ch_res(C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs}))), Arr.AR.toArr(T2), key2, False{}, []}), c, base, fuel, lim, e), C.cr_of(C.ac_list(jalln(z, Con{Rg{jl, jx}, rs}, []), C.Cb{c, base}, e, True{}, fuel, lim, key2), suf),
    Equal.cong(C.Ja, C.Cr, a => C.ch_res(a, c, base, fuel, lim, e), C.ja_loop(hsxs(z, hs, Con{hsx(z, hl), suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs}))), Arr.AR.toArr(T2), key2, False{}, []}),
      Equal.trans(C.Ja, C.ja_loop(hsxs(z, hs, Con{hsx(z, hl), suf}), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), C.ja_loop(suf, C.ja_step(hsx(z, hl), C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []})), C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs}))), Arr.AR.toArr(T2), key2, False{}, []}),
        JLOOP(z, hs, rs0, T0, key0, rs, T, key, Con{hsx(z, hl), suf}, j),
        Equal.cong(C.Ja, C.Ja, a => C.ja_loop(suf, a), C.ja_step(hsx(z, hl), C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs}))), Arr.AR.toArr(T2), key2, False{}, []}, es))),
    Equal.trans(C.Cr, C.ch_res(C.ja_loop(suf, C.Ja{Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs}))), Arr.AR.toArr(T2), key2, False{}, []}), c, base, fuel, lim, e), C.cr_of(C.ac_list(C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs})))))), []), C.Cb{c, base}, e, True{}, fuel, lim, key2), suf), C.cr_of(C.ac_list(jalln(z, Con{Rg{jl, jx}, rs}, []), C.Cb{c, base}, e, True{}, fuel, lim, key2), suf),
      CLF(suf, Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs}))), Arr.AR.toArr(T2), key2, [], c, base, fuel, lim, e),
      Equal.cong(List<&1, C.Jr>, C.Cr, l => C.cr_of(C.ac_list(l, C.Cb{c, base}, e, True{}, fuel, lim, key2), suf), C.ju_list(C.res_tree(C.jt_tree(32n, List.reverse(&1, C.Jt, Lj.jts(z, Lj.ones(acc(Con{Rg{jl, jx}, rs})))))), []), jalln(z, Con{Rg{jl, jx}, rs}, []), JLS(z, Con{Rg{jl, jx}, rs}, e32, h32, hn))))

# Exported: the good regions hs and no more: ch_res takes over their jobs
def RUNE(+z: List<&2, U32>, +hs: List<&2, Hr>, +rs0: List<&2, Rg>, +T0: Arr.D.BT, +key0: U32, +rs: List<&2, Rg>, +T: Arr.D.BT, +key: U32, +j: HT<z, hs, rs0, T0, key0, rs, T, key>,
    -c: C.Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat, +e32: Nat, +h32: {e32 == 32n : Nat}, +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(acc(rs), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool})
    -> {C.ch_res(C.ja_loop(hsxs(z, hs, []), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), c, base, fuel, lim, e) == C.cr_of(C.ac_list(jalln(z, rs, []), C.Cb{c, base}, e, True{}, fuel, lim, key), []) : C.Cr}:
  Equal.trans(C.Cr, C.ch_res(C.ja_loop(hsxs(z, hs, []), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), c, base, fuel, lim, e), C.ch_res(C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}, c, base, fuel, lim, e), C.cr_of(C.ac_list(jalln(z, rs, []), C.Cb{c, base}, e, True{}, fuel, lim, key), []),
    Equal.cong(C.Ja, C.Cr, a => C.ch_res(a, c, base, fuel, lim, e), C.ja_loop(hsxs(z, hs, []), C.Ja{Lj.jts(z, Lj.ones(acc(rs0))), Arr.AR.toArr(T0), key0, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(acc(rs))), Arr.AR.toArr(T), key, True{}, []}, JLOOP(z, hs, rs0, T0, key0, rs, T, key, [], j)),
    CHR(z, rs, Arr.AR.toArr(T), key, True{}, [], c, base, fuel, lim, e, e32, h32, hn))
