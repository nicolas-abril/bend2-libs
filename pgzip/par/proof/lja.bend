# The jobs of a region (chain.bend's ja_cks, ja_fin): one for each of its
# chunks, in order, each with the table its lanes were resolved through in
# lgr's model and the key the one before it ended at; and the tree of jobs
# (jt_tree, res_tree, ju_list) keeps them all and their order.
# Written by gen_lreg.py from lja.in.
import Base
import ../../../byte-words/words.bend as Words
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/cr2.bend as Cr2
import ../../../deflate/proof/cs5.bend as C5
import ../../../deflate/proof/cs1.bend as C1
import ../../../deflate/proof/decoder.bend as Dc
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/gzip.bend as Gz
import ../../../gzip-frame/proof/gsz.bend as Gsz
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gb1.bend as Gb1
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gs2.bend as Gs2
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs6.bend as Gs6
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gs8.bend as G8
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../../../gzip-frame/proof/gch4.bend as Gh4
import ../../../deflate/proof/hft.bend as Hf
import ../../../gzip-frame/proof/gsi.bend as Gi
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gsk.bend as Gk
import ../../../gzip-frame/proof/gsl.bend as Gl
import ../../../gzip-frame/proof/gsn.bend as Gn
import ../../../gzip-frame/proof/gsp.bend as Gp
import ../../../gzip-frame/proof/gsq.bend as Gq
import ../../../gzip-frame/proof/gs9.bend as Gs9
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gzw7.bend as Z7
import ../../../gzip-frame/proof/gzwf.bend as Gwf
import ../../../gzip-frame/proof/gzwi.bend as Gwi
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/gget.bend as Gg
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lseg.bend as Lg

import ./ltab.bend as Tb
import ./lacc.bend as Lac
import ./lrep.bend as Rep
import ../../../deflate/proof/wout.bend as Wo
import ../resw.bend as Rw

# The jobs
# --------
# a job: a chunk before its region's last (its reader has no input), or the
# last, ending at x in the view (I, N, n, d) of the input
type Jm is Data:
  JC{t: Arr.D.BT, T: Arr.D.BT, pos: U32, bp: U32, ms: List<&2, C.Mk>, key: U32, inb: U32, eof: Bool, vs: U32}
  JX{x: Lg1.Xd, T: Arr.D.BT, ms: List<&2, C.Mk>, key: U32, I: Nat, N: Nat, n: U32, d: Nat, inb: U32, eof: Bool, vs: U32}

def jb(+z: List<&2, U32>, +j: Jm) -> C.Jb:
  match j:
    case JC{+t, +T, +pos, +bp, +ms, +key, +inb, +eof, +vs}:
      C.Jb{W.Wz{Lac.ckr(bp), Arr.AR.toArr(t), pos, W.PHead{}, False{}}, ms, Arr.AR.toArr(T), inb, eof, vs, key}
    case JX{+x, +T, +ms, +key, +I, +N, +n, +d, +inb, +eof, +vs}:
      C.Jb{Lg1.xw(x, z, I, N, n, d), ms, Arr.AR.toArr(T), inb, eof, vs, key}

type Mt is Data:
  TZ{}
  TO{j: Jm}
  TN{l: Mt, r: Mt}

def jt(+z: List<&2, U32>, +t: Mt) -> C.Jt:
  match t:
    case TZ{}:
      C.JNil{}
    case TO{+j}:
      C.JOne{jb(z, j)}
    case TN{+l, +r}:
      C.JNode{jt(z, l), jt(z, r)}

def jts(+z: List<&2, U32>, +ts: List<&2, Mt>) -> List<&1, C.Jt>:
  match ts:
    case Nil{}:
      []
    case Con{+t, +r}:
      Con{jt(z, t), jts(z, r)}

# the leaves in order
def lvs(+t: Mt, +acc: List<&2, Jm>) -> List<&2, Jm>:
  match t:
    case TZ{}:
      acc
    case TO{+j}:
      Con{j, acc}
    case TN{+l, +r}:
      lvs(l, lvs(r, acc))

def lvl(+ts: List<&2, Mt>) -> List<&2, Jm>:
  match ts:
    case Nil{}:
      []
    case Con{+t, +r}:
      lvs(t, lvl(r))

# the jobs done
def jrs(+z: List<&2, U32>, +js: List<&2, Jm>) -> List<&1, C.Jr>:
  match js:
    case Nil{}:
      []
    case Con{+j, +r}:
      Con{C.res1(jb(z, j)), jrs(z, r)}

# The tree of the jobs
# --------------------
# a tree's results are its leaves'
def RTE(+z: List<&2, U32>, t: Mt, +acc: List<&2, Jm>) -> {C.ju_list(C.res_tree(jt(z, t)), jrs(z, acc)) == jrs(z, lvs(t, acc)) : List<&1, C.Jr>}:
  match t:
    case TZ{}:
      {==}
    case TO{+j}:
      {==}
    case TN{+l, +r}:
      Equal.trans(List<&1, C.Jr>, C.ju_list(C.res_tree(jt(z, l)), C.ju_list(C.res_tree(jt(z, r)), jrs(z, acc))), C.ju_list(C.res_tree(jt(z, l)), jrs(z, lvs(r, acc))), jrs(z, lvs(l, lvs(r, acc))),
        Equal.cong(List<&1, C.Jr>, List<&1, C.Jr>, l1 => C.ju_list(C.res_tree(jt(z, l)), l1), C.ju_list(C.res_tree(jt(z, r)), jrs(z, acc)), jrs(z, lvs(r, acc)), RTE(z, r, acc)), RTE(z, l, lvs(r, acc)))

# one level, on the model
def prs(+ts: List<&2, Mt>) -> List<&2, Mt>:
  match ts:
    case Nil{}:
      []
    case Con{+a, +q}:
      match q:
        case Nil{}:
          [a]
        case Con{+b, +t}:
          Con{TN{a, b}, prs(t)}

def PRE(+z: List<&2, U32>, ts: List<&2, Mt>) -> {C.jt_pairs(jts(z, ts)) == jts(z, prs(ts)) : List<&1, C.Jt>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+a, +q}:
      match q:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          Equal.cong(List<&1, C.Jt>, List<&1, C.Jt>, l => Con{C.JNode{jt(z, a), jt(z, b)}, l}, C.jt_pairs(jts(z, t)), jts(z, prs(t)), PRE(z, t))

def PRL(ts: List<&2, Mt>) -> {lvl(prs(ts)) == lvl(ts) : List<&2, Jm>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+a, +q}:
      match q:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          Equal.cong(List<&2, Jm>, List<&2, Jm>, l => lvs(a, lvs(b, l)), lvl(prs(t)), lvl(t), PRL(t))

def lnm(+ts: List<&2, Mt>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+a, +r}:
      1n+lnm(r)

# a level halves them
def PRN(ts: List<&2, Mt>, +P: Nat, +h: {Nat.is_lt(lnm(ts), 1n+Nat.double(P)) == True{} : Bool}) -> {Nat.is_lt(lnm(prs(ts)), 1n+P) == True{} : Bool}:
  match ts P:
    case Nil{} P:
      {==}
    case Con{+a, Nil{}} 0n:
      h
    case Con{+a, Con{+b, +t}} 0n:
      Nt.lt0.no({Nat.is_lt(1n+lnm(prs(t)), 1n) == True{} : Bool}, 1n+lnm(t), h)
    case Con{+a, Nil{}} 1n+(+p):
      {==}
    case Con{+a, Con{+b, +t}} 1n+(+p):
      PRN(t, p, h)

# the tree built
def mtr(n: Nat, +ts: List<&2, Mt>) -> Mt:
  match n ts:
    case n Nil{}:
      TZ{}
    case 0n Con{+a, +t}:
      a
    case 1n+p Con{+a, +t}:
      mtr(p, prs(Con{a, t}))

def MTE(n: Nat, +z: List<&2, U32>, +ts: List<&2, Mt>) -> {C.jt_tree(n, jts(z, ts)) == jt(z, mtr(n, ts)) : C.Jt}:
  match n ts:
    case 0n Nil{}:
      {==}
    case 1n+p Nil{}:
      {==}
    case 0n Con{+a, +t}:
      {==}
    case 1n+(+p) Con{+a, +t}:
      Equal.trans(C.Jt, C.jt_tree(p, C.jt_pairs(jts(z, Con{a, t}))), C.jt_tree(p, jts(z, prs(Con{a, t}))), jt(z, mtr(p, prs(Con{a, t}))),
        Equal.cong(List<&1, C.Jt>, C.Jt, l => C.jt_tree(p, l), C.jt_pairs(jts(z, Con{a, t})), jts(z, prs(Con{a, t})), PRE(z, Con{a, t})), MTE(p, z, prs(Con{a, t})))

# none is lost: up to 2^n trees
def MTL(n: Nat, +ts: List<&2, Mt>, +h: {Nat.is_lt(lnm(ts), 1n+Arr.AR.P2(n)) == True{} : Bool}) -> {lvs(mtr(n, ts), []) == lvl(ts) : List<&2, Jm>}:
  match n ts:
    case 0n Nil{}:
      {==}
    case 1n+p Nil{}:
      {==}
    case 0n Con{+a, Nil{}}:
      {==}
    case 0n Con{+a, Con{+b, +t}}:
      Nt.lt0.no({lvs(a, []) == lvs(a, lvs(b, lvl(t))) : List<&2, Jm>}, lnm(t), h)
    case 1n+(+p) Con{+a, +t}:
      Equal.trans(List<&2, Jm>, lvs(mtr(p, prs(Con{a, t})), []), lvl(prs(Con{a, t})), lvl(Con{a, t}), MTL(p, prs(Con{a, t}), PRN(Con{a, t}, Arr.AR.P2(p), h)), PRL(Con{a, t}))

# Exported: every job is done, in order
def TREE(n: Nat, +z: List<&2, U32>, +ts: List<&2, Mt>, +h: {Nat.is_lt(lnm(ts), 1n+Arr.AR.P2(n)) == True{} : Bool}) -> {C.ju_list(C.res_tree(C.jt_tree(n, jts(z, ts))), []) == jrs(z, lvl(ts)) : List<&1, C.Jr>}:
  +nn = n
  Equal.trans(List<&1, C.Jr>, C.ju_list(C.res_tree(C.jt_tree(nn, jts(z, ts))), []), C.ju_list(C.res_tree(jt(z, mtr(nn, ts))), []), jrs(z, lvl(ts)), Equal.cong(C.Jt, List<&1, C.Jr>, t => C.ju_list(C.res_tree(t), []), C.jt_tree(nn, jts(z, ts)), jt(z, mtr(nn, ts)), MTE(nn, z, ts)),
    Equal.trans(List<&1, C.Jr>, C.ju_list(C.res_tree(jt(z, mtr(nn, ts))), []), jrs(z, lvs(mtr(nn, ts), [])), jrs(z, lvl(ts)), RTE(z, mtr(nn, ts), []), Equal.cong(List<&2, Jm>, List<&1, C.Jr>, l => jrs(z, l), lvs(mtr(nn, ts), []), lvl(ts), MTL(nn, ts, h))))

# The jobs of a region's chunks
# -----------------------------
def ones(+js: List<&2, Jm>) -> List<&2, Mt>:
  match js:
    case Nil{}:
      []
    case Con{+j, +r}:
      Con{TO{j}, ones(r)}

# the key after a chunk whose reader had come to byte bp of the view at inb
def kb(+bp: U32, +inb: U32) -> U32:
  (((bp + inb) << 3n) - 0 : U32)

# the jobs jl (latest first) of chunks, as lgr's CS
type JL<-e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -key0: U32, -inb: U32, -eof: Bool, -vs: U32, -jl: List<&2, Jm>, -T: Arr.D.BT, -W: List<&2, U32>, -G: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>, -key: U32> is Data:
  L0{e1: {jl == [] : List<&2, Jm>}, e2: {T == T0 : Arr.D.BT}, e3: {W == W0 : List<&2, U32>}, e4: {G == G0 : List<&2, U32>}, e5: {done == done0 : List<&2, U32>}, e6: {D == D0 : List<&2, U32>}, e7: {key == key0 : U32}}
  L1{j1: List<&2, Jm>, T1: Arr.D.BT, W1: List<&2, U32>, G1: List<&2, U32>, done1: List<&2, U32>, D1: List<&2, U32>, key1: U32, pv: JL<e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, j1, T1, W1, G1, done1, D1, key1>,
     t: Arr.D.BT, pos: U32, bp: U32, ms: List<&2, C.Mk>, os: List<&2, U32>, e1: {jl == Con{JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1} : List<&2, Jm>}, hr: {Bool.and(Arr.AR.perf(1n+e0, t), Rep.rep(T1, 1n+e0, t, os)) == True{} : Bool}, hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, hT1: {Tb.TW(T1, W1) == True{} : Bool},
     ps: Lg1.PS<W1, done1, D1, ms, os, done, D>, e3: {W == Wo.tk(Q, os) : List<&2, U32>}, e4: {G == Lk.lapp(Wo.dp(Q, os), G1) : List<&2, U32>}, e7: {key == kb(bp, inb) : U32}}

def CSZ(-e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -ks: List<&2, Lg1.Cr>, -T: Arr.D.BT, -W: List<&2, U32>, -G: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>, cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done, D>) -> Nat:
  match cs:
    case Lg1.C0{+e1, +e2, +e3, +e4, +e5, +e6}:
      0n
    case Lg1.C1{+k1, +T1, +W1, +G1, +done1, +D1, +pv, +t, +pos, +bp, +ms, +os, +e1, +hr, +hat, +hO, +hB, +hT1, +ps, +nx, +e3, +e4}:
      1n+CSZ(e0, lim, Q, T0, W0, G0, done0, D0, k1, T1, W1, G1, done1, D1, pv)

# chain.bend's loop over the chunks, latest first
def CKR.c(-r: List<&2, Lg1.Cr>, -acc: List<&1, C.Ck>, -c: C.Ck, -a: C.Ja, +inb: U32, +eof: Bool, +vs: U32,
    +h1: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), Con{c, acc}), a, inb, eof, vs) == C.ja_cks(Con{c, acc}, C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), []), a, inb, eof, vs), inb, eof, vs) : C.Ja},
    +h2: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), [c]), a, inb, eof, vs) == C.ja_cks([c], C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), []), a, inb, eof, vs), inb, eof, vs) : C.Ja})
    -> {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), Con{c, acc}), a, inb, eof, vs) == C.ja_cks(acc, C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), [c]), a, inb, eof, vs), inb, eof, vs) : C.Ja}:
  %Equal.sym(C.Ja, C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), [c]), a, inb, eof, vs), C.ja_cks([c], C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), []), a, inb, eof, vs), inb, eof, vs), h2)
    : {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(r), Con{c, acc}), a, inb, eof, vs) == C.ja_cks(acc, _, inb, eof, vs) : C.Ja}
  h1

def CKR(ks: List<&2, Lg1.Cr>, -acc: List<&1, C.Ck>, -a: C.Ja, +inb: U32, +eof: Bool, +vs: U32)
    -> {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), acc), a, inb, eof, vs) == C.ja_cks(acc, C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), a, inb, eof, vs), inb, eof, vs) : C.Ja}:
  match ks:
    case Nil{}:
      {==}
    case Con{Lg1.Cr{+t, +pos, +bp, +ms}, +r}:
      CKR.c(r, acc, C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}, a, inb, eof, vs, CKR(r, Con{C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}, acc}, a, inb, eof, vs), CKR(r, [C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}], a, inb, eof, vs))

# one chunk
def CK1(+z: List<&2, U32>, +js: List<&2, Jm>, +t: Arr.D.BT, +T1: Arr.D.BT, +T: Arr.D.BT, +pos: U32, +bp: U32, +ms: List<&2, C.Mk>, +key1: U32, -rest: List<&1, C.Sx>, +inb: U32, +eof: Bool, +vs: U32,
    +nx: {Rw.next(Arr.AR.toArr(t), pos, Arr.AR.toArr(T1), Rw.blank()) == Rw.Nt{Arr.AR.toArr(t), Arr.AR.toArr(T1), Arr.AR.toArr(T)} : Rw.Nt})
    -> {C.ja_ck(C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}, C.Ja{jts(z, ones(js)), Arr.AR.toArr(T1), key1, True{}, rest}, inb, eof, vs) == C.Ja{jts(z, ones(Con{JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, js})), Arr.AR.toArr(T), kb(bp, inb), True{}, rest} : C.Ja}:
  Equal.cong(Rw.Nt, C.Ja, r => C.ja_w(C.nw_of(r, Lac.ckr(bp), pos, W.PHead{}, False{}), ms, jts(z, ones(js)), inb, eof, vs, key1, kb(bp, inb), True{}, rest), Rw.next(Arr.AR.toArr(t), pos, Arr.AR.toArr(T1), Rw.blank()), Rw.Nt{Arr.AR.toArr(t), Arr.AR.toArr(T1), Arr.AR.toArr(T)}, nx)

# two blocks of jobs
def lap(+a: List<&2, Jm>, +b: List<&2, Jm>) -> List<&2, Jm>:
  match a:
    case Nil{}:
      b
    case Con{+j, +r}:
      Con{j, lap(r, b)}

type JCX<-z: List<&2, U32>, -js: List<&2, Jm>, -rest: List<&1, C.Sx>, -e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -key0: U32, -inb: U32, -eof: Bool, -vs: U32, -ks: List<&2, Lg1.Cr>, -T: Arr.D.BT, -W: List<&2, U32>, -G: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  JCX{jl: List<&2, Jm>, key: U32, ej: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{jts(z, ones(js)), Arr.AR.toArr(T0), key0, True{}, rest}, inb, eof, vs) == C.Ja{jts(z, ones(lap(jl, js))), Arr.AR.toArr(T), key, True{}, rest} : C.Ja}, jr: JL<e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key>}

# the loop's value with one chunk more
def JCK.e(+z: List<&2, U32>, +js: List<&2, Jm>, -rest: List<&1, C.Sx>, +T0: Arr.D.BT, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +ks: List<&2, Lg1.Cr>, +t: Arr.D.BT, +T1: Arr.D.BT, +T: Arr.D.BT, +pos: U32, +bp: U32, +ms: List<&2, C.Mk>, +jl: List<&2, Jm>, +key: U32,
    +ej: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{jts(z, ones(js)), Arr.AR.toArr(T0), key0, True{}, rest}, inb, eof, vs) == C.Ja{jts(z, ones(lap(jl, js))), Arr.AR.toArr(T1), key, True{}, rest} : C.Ja}, +nx: {Rw.next(Arr.AR.toArr(t), pos, Arr.AR.toArr(T1), Rw.blank()) == Rw.Nt{Arr.AR.toArr(t), Arr.AR.toArr(T1), Arr.AR.toArr(T)} : Rw.Nt})
    -> {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(Con{Lg1.Cr{t, pos, bp, ms}, ks}), []), C.Ja{jts(z, ones(js)), Arr.AR.toArr(T0), key0, True{}, rest}, inb, eof, vs) == C.Ja{jts(z, ones(lap(Con{JC{t, T1, pos, bp, ms, key, inb, eof, vs}, jl}, js))), Arr.AR.toArr(T), kb(bp, inb), True{}, rest} : C.Ja}:
  %CK1(z, lap(jl, js), t, T1, T, pos, bp, ms, key, rest, inb, eof, vs, nx) : {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(Con{Lg1.Cr{t, pos, bp, ms}, ks}), []), C.Ja{jts(z, ones(js)), Arr.AR.toArr(T0), key0, True{}, rest}, inb, eof, vs) == _ : C.Ja}
  %ej : {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(Con{Lg1.Cr{t, pos, bp, ms}, ks}), []), C.Ja{jts(z, ones(js)), Arr.AR.toArr(T0), key0, True{}, rest}, inb, eof, vs) == C.ja_ck(C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}, _, inb, eof, vs) : C.Ja}
  CKR(ks, [C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}], C.Ja{jts(z, ones(js)), Arr.AR.toArr(T0), key0, True{}, rest}, inb, eof, vs)

def JCK.s(+z: List<&2, U32>, +js: List<&2, Jm>, -rest: List<&1, C.Sx>, +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +k1: List<&2, Lg1.Cr>, +T1: Arr.D.BT, +W1: List<&2, U32>, +G1: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +t: Arr.D.BT, +T: Arr.D.BT, +pos: U32, +bp: U32, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hr: {Bool.and(Arr.AR.perf(1n+e0, t), Rep.rep(T1, 1n+e0, t, os)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hT1: {Tb.TW(T1, W1) == True{} : Bool}, +ps: Lg1.PS<W1, done1, D1, ms, os, done, D>,
    +nx: {Rw.next(Arr.AR.toArr(t), pos, Arr.AR.toArr(T1), Rw.blank()) == Rw.Nt{Arr.AR.toArr(t), Arr.AR.toArr(T1), Arr.AR.toArr(T)} : Rw.Nt}, r: JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, k1, T1, W1, G1, done1, D1>)
    -> JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, Con{Lg1.Cr{t, pos, bp, ms}, k1}, T, Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1), done, D>:
  match r:
    case JCX{+jl, +key, +ej, +jr}:
      +J : Jm = JC{t, T1, pos, bp, ms, key, inb, eof, vs}
      JCX{Con{J, jl}, kb(bp, inb), JCK.e(z, js, rest, T0, key0, inb, eof, vs, k1, t, T1, T, pos, bp, ms, jl, key, ej, nx), L1{jl, T1, W1, G1, done1, D1, key, jr, t, pos, bp, ms, os, {==}, hr, hat, hO, hB, hT1, ps, {==}, {==}, {==}}}

def JCK.f(fu: Nat, +z: List<&2, U32>, +js: List<&2, Jm>, -rest: List<&1, C.Sx>, +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +ks: List<&2, Lg1.Cr>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done, D>, +hf: {Nat.is_lt(CSZ(e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done, D, cs), fu) == True{} : Bool}) -> JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, ks, T, W, G, done, D>:
  match fu cs:
    case 0n cs:
      Nt.lt0.no(JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, ks, T, W, G, done, D>, CSZ(e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done, D, cs), hf)
    case 1n+(+u) Lg1.C0{+e1, +e2, +e3, +e4, +e5, +e6}:
      %Equal.sym(List<&2, Lg1.Cr>, ks, [], e1) : JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, _, T, W, G, done, D>
      %Equal.sym(Arr.D.BT, T, T0, e2) : JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, [], _, W, G, done, D>
      JCX{[], key0, {==}, L0{{==}, {==}, e3, e4, e5, e6, {==}}}
    case 1n+(+u) Lg1.C1{+k1, +T1, +W1, +G1, +done1, +D1, +pv, +t, +pos, +bp, +ms, +os, +e1, +hr, +hat, +hO, +hB, +hT1, +ps, +nx, +e3, +e4}:
      %Equal.sym(List<&2, Lg1.Cr>, ks, Con{Lg1.Cr{t, pos, bp, ms}, k1}, e1) : JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, _, T, W, G, done, D>
      %Equal.sym(List<&2, U32>, W, Wo.tk(Q, os), e3) : JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, Con{Lg1.Cr{t, pos, bp, ms}, k1}, T, _, G, done, D>
      %Equal.sym(List<&2, U32>, G, Lk.lapp(Wo.dp(Q, os), G1), e4) : JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, Con{Lg1.Cr{t, pos, bp, ms}, k1}, T, Wo.tk(Q, os), _, done, D>
      JCK.s(z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, k1, T1, W1, G1, done1, D1, t, T, pos, bp, ms, os, done, D, hr, hat, hO, hB, hT1, ps, nx, JCK.f(u, z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, k1, T1, W1, G1, done1, D1, pv, hf))

# Exported: a region's chunks before its last as jobs, after the jobs js
def JCK(+z: List<&2, U32>, +js: List<&2, Jm>, -rest: List<&1, C.Sx>, +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +ks: List<&2, Lg1.Cr>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done, D>) -> JCX<z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, ks, T, W, G, done, D>:
  +m = CSZ(e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done, D, cs)
  JCK.f(1n+m, z, js, rest, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, ks, T, W, G, done, D, cs, Nt.lt.self(m))
