# tar x's two stops on bad input (LAWS' tar_gz_bad, tar_bad_header).
# gzip'd input whose trailer disagrees with the decoded bytes (Wo.gz_bad,
# with the textbook CRC Crc32.pure) dies before the walk, so tar x writes
# nothing (GZBAD); fast's CRC is pure's on any array (every array is a
# tree, TOFS, and crcf's FAST holds on trees). A header whose checksum fails reads as kind
# Ustar.bad_kind(), and the walk dies there with the files it wrote before
# it (BADH).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../crc32/crc32.bend as Crc32
import ../../gzip-frame/gzip.bend as Gzip
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ../world.bend as Wo
import ./crcf.bend as CF
import ./crcb.bend as CB

# Any array is a tree
# -------------------

# an array is the tree it is built as
def TN2(+tl: Arr.D.BT, -l: Array<U32>, +el: {Arr.AR.toArr(tl) == l : Array<U32>}, -r: Array<U32>, sr: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == r : Array<U32>}>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == ANode{l, r} : Array<U32>}>:
  match sr:
    case (+tr, +er):
      (Arr.BTN{tl, tr}, Equal.trans(Array<U32>, ANode{Arr.AR.toArr(tl), Arr.AR.toArr(tr)}, ANode{l, Arr.AR.toArr(tr)}, ANode{l, r},
        Equal.cong(Array<U32>, Array<U32>, x => ANode{x, Arr.AR.toArr(tr)}, Arr.AR.toArr(tl), l, el),
        Equal.cong(Array<U32>, Array<U32>, x => ANode{l, x}, Arr.AR.toArr(tr), r, er)))

def TN1(-l: Array<U32>, -r: Array<U32>, sl: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == l : Array<U32>}>, sr: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == r : Array<U32>}>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == ANode{l, r} : Array<U32>}>:
  match sl:
    case (+tl, +el):
      TN2(tl, l, el, r, sr)

def TOFS(a: Array<U32>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>:
  match a:
    case ALeaf{+x}:
      (Arr.BTL{x}, {==})
    case ANode{l, r}:
      TN1(l, r, TOFS(l), TOFS(r))

# fast's CRC from 0 is pure's, on a tree
def FPT(+t: Arr.D.BT, +n: U32, +p: U32) -> {Crc32.fast(Arr.AR.toArr(t), 0, n, p) == Crc32.pure(Arr.AR.toArr(t), 0, n, p) : Array<U32> & U32}:
  %Equal.sym(U32, 0, U32{WCon{False{}, WCon{False{}, CB.tl2(0)}}}, {==}) : {Crc32.fast(Arr.AR.toArr(t), _, n, p) == Crc32.pure(Arr.AR.toArr(t), _, n, p) : Array<U32> & U32}
  CF.FAST(t, CB.tl2(0), n, p)

# Bad gzip input
# --------------

# a stop with nothing written is the empty list, at any depth
def DEAD(d: Nat, st: Tar.St, ans: Tar.Ans) -> {Tar.xt_out(Tar.xt_run(d, Tar.Xt{st, Tar.Xr{ans, [], True{}}})) == [] : List<&2, Tar.Wf>}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      {==}

def BO(+d: Nat, cok: Bool, lok: Bool, a: Array<U32>, +m: U32, +h: {Bool.not(Bool.and(cok, lok)) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_ok(cok, lok, a, m, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match cok:
    case False{}:
      DEAD(d, Tar.SDie{}, Tar.AGo{})
    case True{}:
      match lok:
        case False{}:
          DEAD(d, Tar.SDie{}, Tar.AGo{})
        case True{}:
          Arr.C1.Bool.clash.ft({Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_ok(True{}, True{}, a, m, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}, h)

def BC(+d: Nat, r: Array<U32> & U32, +m: U32, +crc: U32, +isize: U32, +h: {Wo.gz_bad_crc(r, m, crc, isize) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_crc(r, m, crc, isize, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match r:
    case (a, +c):
      BO(d, U32.is_eq(c, crc), U32.is_eq(m, isize), a, m, h)

def BDT(+d: Nat, -a: Array<U32>, +m: U32, +crc: U32, +isize: U32, sa: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +h: {Wo.gz_bad_crc(Crc32.pure(a, 0, m, 0), m, crc, isize) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_crc(Crc32.fast(a, 0, m, 0), m, crc, isize, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match sa:
    case (+t, +et):
      %et : {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_crc(Crc32.fast(_, 0, m, 0), m, crc, isize, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}
      %Equal.sym(Array<U32> & U32, Crc32.fast(Arr.AR.toArr(t), 0, m, 0), Crc32.pure(Arr.AR.toArr(t), 0, m, 0), FPT(t, m, 0)) : {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_crc(_, m, crc, isize, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}
      BC(d, Crc32.pure(Arr.AR.toArr(t), 0, m, 0), m, crc, isize, Equal.trans(Bool, Wo.gz_bad_crc(Crc32.pure(Arr.AR.toArr(t), 0, m, 0), m, crc, isize), Wo.gz_bad_crc(Crc32.pure(a, 0, m, 0), m, crc, isize), True{}, Equal.cong(Array<U32>, Bool, x => Wo.gz_bad_crc(Crc32.pure(x, 0, m, 0), m, crc, isize), Arr.AR.toArr(t), a, et), h))

def BD(+d: Nat, dd: Gzip.Dc, +h: {Wo.gz_bad_dc(dd) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_check(dd, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match dd:
    case Gzip.Dc{a, +m, +crc, +isize}:
      BDT(d, a, m, crc, isize, TOFS(a), h)

def BZ(+d: Nat, z: Bool, a: Array<U32>, +n: U32, +h: {Wo.gz_bad_z(z, a, n) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_gz(z, a, n, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match z:
    case True{}:
      BD(d, Gzip.decode_checked(a, n), h)
    case False{}:
      Arr.C1.Bool.clash.ft({Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_gz(False{}, a, n, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}, h)

def BP(+d: Nat, r: Array<U32> & Bool, +n: U32, gz: Bool, +h: {Wo.gz_bad_peek(r, n, gz) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_peek(r, n, gz, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match r:
    case (a, m):
      BZ(d, gz || m, a, n, h)

# Exported: tar x of bad gzip input writes nothing
def GZBAD(+bytes: List<&2, U32>, gz: Bool, +bad: {Wo.gz_bad(bytes, gz) == True{} : Bool}) -> {Tar.run_extract(bytes, gz) == [] : List<&2, Tar.Wf>}:
  BP(Tar.depth(), Gzip.is_gzip(Tar.wb_go(bytes, Array.new(U32, Words.depth_for(((Tar.llen(bytes, 0) >> 2n) + 4 : U32)), 0), 0)), Tar.llen(bytes, 0), gz, bad)

# A bad header
# ------------

# Exported: the walk at a header whose checksum fails stops there, with
# the files written before it
def BADH(fuel: Nat, +f: Nat, a: Array<U32>, +name: String, +size: U32, +off: U32, +n: U32, +extract: Bool, +verbose: Bool, +files: List<&2, Tar.Wf>) -> {Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Tar.Wf, files) : List<&2, Tar.Wf>}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      {==}
