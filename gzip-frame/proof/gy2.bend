# decode_verified over the reader (gzip.bend's dv_*): reads of a packed
# array as lists. A read of k bytes from j, in reading order, is rd(t, k,
# j); over a packed z it is the masked z from j, which put_bytes cannot tell
# from z itself (FILLZ, FILLQ); a read is a slice of the whole read (WIN)
# and has k bytes (WLEN); put_bytes into a fresh array packs (DPB0).
import Base
import ../drive.bend as Dr
import ../../byte-words/words.bend as Words
import ../../u64/u64.bend as U64
import ./gy0.bend as Y0
import ./gsf.bend as Gf
import ../../deflate/proof/wu64.bend as Wu
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../proof-kit/gget.bend as Gg
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Reads as lists
# --------------

# gch2's AZ (the same body: its statements convert to H2.AZ's; importing
# gch2 costs over 2.5 GB to check)
def AZ(+d: Nat, +z: List<&2, U32>) -> Array<U32>:
  Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, [])))

def snd(r: Array<U32> & U32) -> U32:
  match r:
    case (a, v):
      v

# the byte at j of the array of t
def bv(+t: Arr.D.BT, +j: U32) -> U32:
  snd(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)))

# k bytes of t's array from byte j, in reading order
def rd(+t: Arr.D.BT, k: Nat, +j: U32) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      Con{bv(t, j), rd(t, p, (j + 1 : U32))}

# every byte masked
def mk(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      Con{U32.and(h, 255), mk(t)}

# the byte j steps on
def adv(a: Nat, +j: U32) -> U32:
  match a:
    case 0n:
      j
    case 1n+p:
      adv(p, (j + 1 : U32))

def BV(+t: Arr.D.BT, +j: U32) -> {bv(t, j) == snd(Words.byte_at(Arr.AR.toArr(t), j)) : U32}:
  Equal.cong(Array<U32> & U32, U32, r => snd(Words.wb_of(r, ((j .&. 3) << 3n : U32))), (Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), Array.get(U32, Arr.AR.toArr(t), (j >> 2n : U32)), Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), (j >> 2n : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), Gg.gget(t, (j >> 2n : U32))))

# get_bytes over t's array reverses rd onto acc
def GR(+k: Nat, +t: Arr.D.BT, +acc: List<&2, U32>, +j: U32) -> {Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), acc}, j) == Dr.Gb{Arr.AR.toArr(t), Lk.rev_onto(rd(t, k, j), acc)} : Dr.Gb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +e0 = Equal.cong(Array<U32> & U32, Dr.Gb, r => Dr.get_bytes(p, Dr.gb_cons(Words.wb_of(r, ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), (j >> 2n : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), Gg.gget(t, (j >> 2n : U32)))
      Equal.trans(Dr.Gb, Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j), Dr.get_bytes(p, Dr.Gb{Arr.AR.toArr(t), Con{bv(t, j), acc}}, (j + 1 : U32)), Dr.Gb{Arr.AR.toArr(t), Lk.rev_onto(rd(t, 1n+p, j), acc)}, e0,
        GR(p, t, Con{bv(t, j), acc}, (j + 1 : U32)))

def RR(+xs: List<&2, U32>, +acc: List<&2, U32>, +ys: List<&2, U32>) -> {List.reverse.go(&2, U32, Lk.rev_onto(xs, acc), ys) == List.reverse.go(&2, U32, acc, Lk.lapp(xs, ys)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RR(t, Con{h, acc}, ys)

def RV(+xs: List<&2, U32>) -> {List.reverse(&2, U32, Lk.rev_onto(xs, [])) == xs : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.reverse(&2, U32, Lk.rev_onto(xs, [])), Lk.lapp(xs, []), xs, RR(xs, [], []), Lk.lapp.nil(xs))

# a read in reading order is rd
def GL(+t: Arr.D.BT, +k: Nat, +j: U32) -> {Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), []}, j)) == rd(t, k, j) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), []}, j)), Y0.gbl(Dr.Gb{Arr.AR.toArr(t), Lk.rev_onto(rd(t, k, j), [])}), rd(t, k, j),
    Equal.cong(Dr.Gb, List<&2, U32>, g => Y0.gbl(g), Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), []}, j), Dr.Gb{Arr.AR.toArr(t), Lk.rev_onto(rd(t, k, j), [])}, GR(k, t, [], j)),
    RV(rd(t, k, j)))

def RL(+t: Arr.D.BT, +k: Nat, +j: U32) -> {Pk.lenn(rd(t, k, j)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => 1n+y, Pk.lenn(rd(t, p, (j + 1 : U32))), p, RL(t, p, (j + 1 : U32)))

# Arithmetic and lists
# --------------------

def SUBLE(+I: Nat, +L: Nat, +k: Nat, +h: {Nat.is_lt(L, Nat.add(I, k)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(L, I), k) == False{} : Bool}:
  match I L:
    case 0n 0n:
      h
    case 0n 1n+(+l):
      h
    case 1n+(+i) 0n:
      Nt.clash.ft({Nat.is_lt(Nat.sub(0n, 1n+i), k) == False{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, Nat.add(1n+i, k)), False{}, h))
    case 1n+(+i) 1n+(+l):
      SUBLE(i, l, k, h)

def SUBZ(+N: Nat, +O: Nat, +h: {Nat.is_lt(O, N) == False{} : Bool}) -> {Nat.sub(N, O) == 0n : Nat}:
  match N O:
    case 0n _:
      {==}
    case 1n+(+m) 0n:
      Nt.clash.ft({Nat.sub(1n+m, 0n) == 0n : Nat}, Equal.sym(Bool, Nat.is_lt(0n, 1n+m), False{}, h))
    case 1n+(+m) 1n+(+o):
      SUBZ(m, o, h)

def DRL(+l: List<&2, U32>, +O: Nat) -> {Pk.lenn(List.drop(&2, U32, l, O)) == Nat.sub(Pk.lenn(l), O) : Nat}:
  match l O:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      DRL(t, p)

def TKM(+l: List<&2, U32>, +K: Nat) -> {List.take(&2, U32, l, Nat.min(Pk.lenn(l), K)) == List.take(&2, U32, l, K) : List<&2, U32>}:
  match l K:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{x, r}, List.take(&2, U32, t, Nat.min(Pk.lenn(t), p)), List.take(&2, U32, t, p), TKM(t, p))

def TZ(+l: List<&2, U32>, +K: Nat, +h: {Pk.lenn(l) == 0n : Nat}) -> {List.take(&2, U32, l, K) == [] : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Nt.clash0({List.take(&2, U32, Con{x, t}, K) == [] : List<&2, U32>}, Pk.lenn(t), Equal.sym(Nat, 1n+Pk.lenn(t), 0n, h))

# adv(a, j) is j + a, below 2^32
def ADV(+a: Nat, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +h: {Nat.is_lt(Nat.add(J, a), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(adv(a, j)) == Nat.add(J, a) : Nat}:
  match a:
    case 0n:
      Equal.trans(Nat, U32.to_nat(j), J, Nat.add(J, 0n), hj, Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J)))
    case 1n+(+p):
      +es = Arr.C4.Nat.add_succ(J, p)
      +hS = Wu.RWL(1n+Nat.add(J, p), Nat.add(J, 1n+p), Arr.C4.Nat.up(32n, 1n), True{}, Equal.sym(Nat, Nat.add(J, 1n+p), 1n+Nat.add(J, p), es), h)
      +h1 = Nt.le.lt(1n+J, 1n+Nat.add(J, p), Arr.C4.Nat.up(32n, 1n), Nt.le.addr(J, p), hS)
      +sg = Nt.succ.gen(j, J, hj, h1)
      +hS2 = Wu.RWL(Nat.add(1n+J, p), 1n+Nat.add(J, p), Arr.C4.Nat.up(32n, 1n), True{}, {==}, hS)
      +ih = ADV(p, (j + 1 : U32), 1n+J, sg, hS2)
      Equal.trans(Nat, U32.to_nat(adv(1n+p, j)), Nat.add(1n+J, p), Nat.add(J, 1n+p), ih, Equal.sym(Nat, Nat.add(J, 1n+p), 1n+Nat.add(J, p), es))

# dropping a of a read reads on from a further
def DR(+t: Arr.D.BT, +N: Nat, +a: Nat, +j: U32) -> {List.drop(&2, U32, rd(t, N, j), a) == rd(t, Nat.sub(N, a), adv(a, j)) : List<&2, U32>}:
  match N a:
    case 0n 0n:
      {==}
    case 0n 1n+(+b):
      {==}
    case 1n+(+m) 0n:
      {==}
    case 1n+(+m) 1n+(+b):
      DR(t, m, b, (j + 1 : U32))

# taking k of a longer read reads k
def TK(+t: Arr.D.BT, +M: Nat, +k: Nat, +j: U32, +h: {Nat.is_lt(M, k) == False{} : Bool}) -> {List.take(&2, U32, rd(t, M, j), k) == rd(t, k, j) : List<&2, U32>}:
  match M k:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      Nt.clash.ft({List.take(&2, U32, rd(t, 0n, j), 1n+q) == rd(t, 1n+q, j) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(0n, 1n+q), False{}, h))
    case 1n+(+m) 0n:
      {==}
    case 1n+(+m) 1n+(+q):
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{bv(t, j), r}, List.take(&2, U32, rd(t, m, (j + 1 : U32)), q), rd(t, q, (j + 1 : U32)), TK(t, m, q, (j + 1 : U32), h))

# Masks
# -----

def BAI(a: Bool, b: Bool) -> {Bool.and(Bool.and(a, b), b) == Bool.and(a, b) : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      match b:
        case False{}:
          {==}
        case True{}:
          {==}

def WAI(n: Nat, w: Word(n), v: Word(n)) -> {Word.and(n, Word.and(n, w, v), v) == Word.and(n, w, v) : Word(n)}:
  match n:
    case 0n:
      match w v:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match w v:
        case WCon{+a, +at} WCon{+b, +bt}:
          Equal.trans(Word(1n+p), WCon{Bool.and(Bool.and(a, b), b), Word.and(p, Word.and(p, at, bt), bt)}, WCon{Bool.and(a, b), Word.and(p, Word.and(p, at, bt), bt)}, WCon{Bool.and(a, b), Word.and(p, at, bt)},
            Equal.cong(Bool, Word(1n+p), z => WCon{z, Word.and(p, Word.and(p, at, bt), bt)}, Bool.and(Bool.and(a, b), b), Bool.and(a, b), BAI(a, b)),
            Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(a, b), z}, Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), WAI(p, at, bt)))

def UAI(x: U32, y: U32) -> {U32.and(U32.and(x, y), y) == U32.and(x, y) : U32}:
  match x y:
    case U32{+w} U32{+v}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, Word.and(32n, w, v), v), Word.and(32n, w, v), WAI(32n, w, v))

# put_bytes masks every byte, into a tree's array
def PMT(+xs: List<&2, U32>, +t: Arr.D.BT, +j: U32) -> {Dr.put_bytes(mk(xs), Arr.AR.toArr(t), j) == Dr.put_bytes(xs, Arr.AR.toArr(t), j) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +q = (j >> 2n : U32)
      +sh = ((j .&. 3) << 3n : U32)
      +j1 = (j + 1 : U32)
      +w = Arr.D.bt.get(t, q)
      +M = (w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295) : U32)
      +V1 = (M .|. U32.shln(U32.and(U32.and(x, 255), 255), U32.to_nat(sh)) : U32)
      +V0 = (M .|. U32.shln(U32.and(x, 255), U32.to_nat(sh)) : U32)
      +eg = Gg.gget(t, q)
      +e1 = Equal.cong(Array<U32> & U32, Array<U32>, g => Dr.put_bytes(mk(r), Dr.put_byte(g, q, sh, U32.and(x, 255)), j1), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), w), eg)
      +e2 = Equal.cong(U32, Array<U32>, v => Dr.put_bytes(mk(r), Array.set(U32, Arr.AR.toArr(t), q, (M .|. U32.shln(v, U32.to_nat(sh)) : U32)), j1), U32.and(U32.and(x, 255), 255), U32.and(x, 255), UAI(x, 255))
      +e3 = Equal.cong(Array<U32>, Array<U32>, b => Dr.put_bytes(mk(r), b, j1), Array.set(U32, Arr.AR.toArr(t), q, V0), Arr.AR.toArr(Gg.bset(t, q, V0)), Gg.gset(t, q, V0))
      +e4 = PMT(r, Gg.bset(t, q, V0), j1)
      +e5 = Equal.cong(Array<U32>, Array<U32>, b => Dr.put_bytes(r, b, j1), Arr.AR.toArr(Gg.bset(t, q, V0)), Array.set(U32, Arr.AR.toArr(t), q, V0), Equal.sym(Array<U32>, Array.set(U32, Arr.AR.toArr(t), q, V0), Arr.AR.toArr(Gg.bset(t, q, V0)), Gg.gset(t, q, V0)))
      +e6 = Equal.cong(Array<U32> & U32, Array<U32>, g => Dr.put_bytes(r, Dr.put_byte(g, q, sh, x), j1), (Arr.AR.toArr(t), w), Array.get(U32, Arr.AR.toArr(t), q), Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), w), eg))
      Equal.trans(Array<U32>, Dr.put_bytes(mk(Con{x, r}), Arr.AR.toArr(t), j), Dr.put_bytes(mk(r), Array.set(U32, Arr.AR.toArr(t), q, V1), j1), Dr.put_bytes(Con{x, r}, Arr.AR.toArr(t), j), e1,
        Equal.trans(Array<U32>, Dr.put_bytes(mk(r), Array.set(U32, Arr.AR.toArr(t), q, V1), j1), Dr.put_bytes(mk(r), Array.set(U32, Arr.AR.toArr(t), q, V0), j1), Dr.put_bytes(Con{x, r}, Arr.AR.toArr(t), j), e2,
          Equal.trans(Array<U32>, Dr.put_bytes(mk(r), Array.set(U32, Arr.AR.toArr(t), q, V0), j1), Dr.put_bytes(mk(r), Arr.AR.toArr(Gg.bset(t, q, V0)), j1), Dr.put_bytes(Con{x, r}, Arr.AR.toArr(t), j), e3,
            Equal.trans(Array<U32>, Dr.put_bytes(mk(r), Arr.AR.toArr(Gg.bset(t, q, V0)), j1), Dr.put_bytes(r, Arr.AR.toArr(Gg.bset(t, q, V0)), j1), Dr.put_bytes(Con{x, r}, Arr.AR.toArr(t), j), e4,
              Equal.trans(Array<U32>, Dr.put_bytes(r, Arr.AR.toArr(Gg.bset(t, q, V0)), j1), Dr.put_bytes(r, Array.set(U32, Arr.AR.toArr(t), q, V0), j1), Dr.put_bytes(Con{x, r}, Arr.AR.toArr(t), j), e5, e6)))))

# the same into any array (given as a tree)
def PM(+xs: List<&2, U32>, -a: Array<U32>, ha: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == a : Array<U32>}>, +j: U32) -> {Dr.put_bytes(mk(xs), a, j) == Dr.put_bytes(xs, a, j) : Array<U32>}:
  match ha:
    case (+T, +eT):
      %eT : {Dr.put_bytes(mk(xs), _, j) == Dr.put_bytes(xs, _, j) : Array<U32>}
      PMT(xs, T, j)

# Reads of a packed list
# ----------------------

# from the end of acc, a read of w reversed onto acc is w masked
def MZ0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +w: List<&2, U32>, +acc: List<&2, U32>, +i: U32, +hi: {U32.to_nat(i) == Pk.lenn(acc) : Nat}, +k: Nat, +hk: {Nat.is_lt(Pk.lenn(w), k) == False{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(w, acc)), Lk.Bd(d)) == True{} : Bool})
    -> {rd(Pk.packr(d, Lk.rev_onto(w, acc)), k, i) == mk(List.take(&2, U32, w, k)) : List<&2, U32>}:
  match w k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+q):
      Nt.clash.ft({rd(Pk.packr(d, Lk.rev_onto(Nil{}, acc)), 1n+q, i) == mk(List.take(&2, U32, Nil{}, 1n+q)) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(0n, 1n+q), False{}, hk))
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+q):
      +rs = Lk.rev_onto(t, Con{x, acc})
      +T = Pk.packr(d, rs)
      +A = Pk.lenn(acc)
      +hA = Lk.RB(Con{x, t}, acc, Lk.Bd(d), hb)
      +hx = Lk.RB(t, Con{x, acc}, Lk.Bd(d), hb)
      +ea = BV(T, i)
      +eb = Equal.cong(Array<U32> & U32, U32, r => snd(r), Words.byte_at(Arr.AR.toArr(T), i), (Arr.AR.toArr(T), Pk.M.byte(d, T, A)), Lk.bt(d, hd, T, Pk.packr.perf(d, rs), i, A, hi, hA))
      +ec = Pk.Read(d, rs, A, Pk.q4.lt(A, Arr.AR.P2(d), hA), hb)
      +ed = Equal.trans(U32, Pk.Sp(rs, A), Pk.Sp(Con{x, acc}, A), U32.and(x, 255), Lk.sp.ro(t, Con{x, acc}, A, Lk.lt.self(A)), Lk.sp.top(x, acc))
      +eh = Equal.trans(U32, bv(T, i), snd(Words.byte_at(Arr.AR.toArr(T), i)), U32.and(x, 255), ea,
        Equal.trans(U32, snd(Words.byte_at(Arr.AR.toArr(T), i)), Pk.M.byte(d, T, A), U32.and(x, 255), eb,
          Equal.trans(U32, Pk.M.byte(d, T, A), Pk.Sp(rs, A), U32.and(x, 255), ec, ed)))
      +ih = MZ0(d, hd, h2, t, Con{x, acc}, (i + 1 : U32), Lk.succ.ok(d, h2, i, A, hi, hx), q, hk, hb)
      Equal.trans(List<&2, U32>, Con{bv(T, i), rd(T, q, (i + 1 : U32))}, Con{U32.and(x, 255), rd(T, q, (i + 1 : U32))}, Con{U32.and(x, 255), mk(List.take(&2, U32, t, q))},
        Equal.cong(U32, List<&2, U32>, v => Con{v, rd(T, q, (i + 1 : U32))}, bv(T, i), U32.and(x, 255), eh),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(x, 255), l}, rd(T, q, (i + 1 : U32)), mk(List.take(&2, U32, t, q)), ih))

# a read from I bytes past the end of acc is w dropped I, masked
def MZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +w: List<&2, U32>, +acc: List<&2, U32>, +I: Nat, +i: U32, +hi: {U32.to_nat(i) == Nat.add(Pk.lenn(acc), I) : Nat}, +k: Nat, +hk: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, w, I)), k) == False{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(w, acc)), Lk.Bd(d)) == True{} : Bool})
    -> {rd(Pk.packr(d, Lk.rev_onto(w, acc)), k, i) == mk(List.take(&2, U32, List.drop(&2, U32, w, I), k)) : List<&2, U32>}:
  match w I:
    case Nil{} 0n:
      MZ0(d, hd, h2, Nil{}, acc, i, Equal.trans(Nat, U32.to_nat(i), Nat.add(Pk.lenn(acc), 0n), Pk.lenn(acc), hi, Arr.C4.Nat.add_zero(Pk.lenn(acc))), k, hk, hb)
    case Con{+x, +t} 0n:
      MZ0(d, hd, h2, Con{x, t}, acc, i, Equal.trans(Nat, U32.to_nat(i), Nat.add(Pk.lenn(acc), 0n), Pk.lenn(acc), hi, Arr.C4.Nat.add_zero(Pk.lenn(acc))), k, hk, hb)
    case Nil{} 1n+(+p):
      match k:
        case 0n:
          {==}
        case 1n+(+q):
          Nt.clash.ft({rd(Pk.packr(d, Lk.rev_onto(Nil{}, acc)), 1n+q, i) == mk(List.take(&2, U32, List.drop(&2, U32, Nil{}, 1n+p), 1n+q)) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(0n, 1n+q), False{}, hk))
    case Con{+x, +t} 1n+(+p):
      MZ(d, hd, h2, t, Con{x, acc}, p, i, Equal.trans(Nat, U32.to_nat(i), Nat.add(Pk.lenn(acc), 1n+p), 1n+Nat.add(Pk.lenn(acc), p), hi, Arr.C4.Nat.add_succ(Pk.lenn(acc), p)), k, hk, hb)

# FILLZ with the position as a Nat and the room as a drop's length
def FZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(d)) == True{} : Bool}, +i: U32, +I: Nat, +hi: {U32.to_nat(i) == I : Nat}, +k: Nat, +hk: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, z, I)), k) == False{} : Bool}, -a: Array<U32>, ha: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == a : Array<U32>}>, +j: U32)
    -> {Dr.put_bytes(Y0.gbl(Dr.get_bytes(k, Dr.Gb{AZ(d, z), []}, i)), a, j) == Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, I), k), a, j) : Array<U32>}:
  +T = Pk.packr(d, Lk.rev_onto(z, []))
  +L = List.take(&2, U32, List.drop(&2, U32, z, I), k)
  +hb = Wu.RWL(Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.Bd(d), True{}, Lk.ro.len0(z), room)
  +e = Equal.trans(List<&2, U32>, Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(T), []}, i)), rd(T, k, i), mk(L), GL(T, k, i), MZ(d, hd, h2, z, [], I, i, hi, k, hk, hb))
  Equal.trans(Array<U32>, Dr.put_bytes(Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(T), []}, i)), a, j), Dr.put_bytes(mk(L), a, j), Dr.put_bytes(L, a, j),
    Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(l, a, j), Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(T), []}, i)), mk(L), e),
    PM(L, a, ha, j))

# below 2^32, the low word is the whole
def LOWc(+H: Nat, +L: Nat, +h: {Cmp.is_eq(Nat.cmp(H, 0n)) == True{} : Bool}) -> {Nat.add(U64.up(32n, H), L) == L : Nat}:
  match H:
    case 0n:
      Equal.cong(Nat, Nat, x => Nat.add(x, L), U64.up(32n, 0n), 0n, Nx.up0(32n))
    case 1n+(+p):
      Nt.clash.ft({Nat.add(U64.up(32n, 1n+p), L) == L : Nat}, h)

def LOW(+x: U64.U64, +h: {Nat.is_lt(U64.to_nat(x), U64.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(U64.low(x)) == U64.to_nat(x) : Nat}:
  match x:
    case U64.U64{+hi, +lo}:
      +A = Nat.add(U64.up(32n, U32.to_nat(hi)), U32.to_nat(lo))
      +h0 = Equal.trans(Bool, Nat.is_lt(A, U64.up(32n, 1n)), Nat.is_lt(U64.to_nat(U64.U64{hi, lo}), U64.up(32n, 1n)), True{},
        Equal.cong(Nat, Bool, y => Nat.is_lt(y, U64.up(32n, 1n)), A, U64.to_nat(U64.U64{hi, lo}), {==}), h)
      +e = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(U32.to_nat(hi), 0n)), Nat.is_lt(A, U64.up(32n, 1n)), True{}, Nx.ISUk(32n, U32.to_nat(hi), U32.to_nat(lo), Wx.uval(lo)), h0)
      Equal.sym(Nat, Nat.add(U64.up(32n, U32.to_nat(hi)), U32.to_nat(lo)), U32.to_nat(lo), LOWc(U32.to_nat(hi), U32.to_nat(lo), e))

# Exported
# --------

# a read of k bytes at i of the packed z, put anywhere, puts z's k bytes at i
def FILLZ.s(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(d)) == True{} : Bool}, +i: U32, +k: Nat, +hk: {Nat.is_lt(Pk.lenn(z), Nat.add(U32.to_nat(i), k)) == False{} : Bool}, -a: Array<U32>, ha: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == a : Array<U32>}>, +j: U32)
    -> {Dr.put_bytes(Y0.gbl(Dr.get_bytes(k, Dr.Gb{AZ(d, z), []}, i)), a, j) == Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(i)), k), a, j) : Array<U32>}:
  +I = U32.to_nat(i)
  +hkd = Wu.RWL(Pk.lenn(List.drop(&2, U32, z, I)), Nat.sub(Pk.lenn(z), I), k, False{}, DRL(z, I), SUBLE(I, Pk.lenn(z), k, hk))
  FZ(d, hd, h2, z, room, i, I, {==}, k, hkd, a, ha, j)

def FQ.c(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +off: U64.U64, +kk: U32, -a: Array<U32>, ha: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == a : Array<U32>}>, +j: U32, c: Bool, +hc: {Nat.is_lt(U64.to_nat(off), U32.to_nat(n)) == c : Bool})
    -> {Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(U64.clamp(U64.sub_sat(U64.from_u32(n), off), kk)), Dr.Gb{AZ(d, z), []}, U64.low(off))), a, j) == Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), a, j) : Array<U32>}:
  match c:
    case True{}:
      +N = U32.to_nat(n)
      +O = U64.to_nat(off)
      +Kk = U32.to_nat(kk)
      +Kp = U32.to_nat(U64.clamp(U64.sub_sat(U64.from_u32(n), off), kk))
      +D = List.drop(&2, U32, z, O)
      +m = Pk.lenn(D)
      +eK = Equal.trans(Nat, Kp, Nat.min(U64.to_nat(U64.sub_sat(U64.from_u32(n), off)), Kk), Nat.min(Nat.sub(N, O), Kk), Wu.CLL(U64.sub_sat(U64.from_u32(n), off), kk),
        Equal.cong(Nat, Nat, y => Nat.min(y, Kk), U64.to_nat(U64.sub_sat(U64.from_u32(n), off)), Nat.sub(N, O), Wu.SUBS(U64.from_u32(n), off, N, O, Wu.FROM32(n), {==})))
      +eL = Equal.trans(Nat, Nat.sub(N, O), Nat.sub(Pk.lenn(z), O), m, Equal.cong(Nat, Nat, y => Nat.sub(y, O), N, Pk.lenn(z), hn), Equal.sym(Nat, m, Nat.sub(Pk.lenn(z), O), DRL(z, O)))
      +eK2 = Equal.trans(Nat, Kp, Nat.min(Nat.sub(N, O), Kk), Nat.min(m, Kk), eK, Equal.cong(Nat, Nat, y => Nat.min(y, Kk), Nat.sub(N, O), m, eL))
      +hO = Arr.BP.lt.trans(O, N, U64.up(32n, 1n), hc, Wx.uval(n))
      +hkd = Wu.RWR(m, Kp, Nat.min(m, Kk), False{}, eK2, Nt.le.flip(Nat.min(m, Kk), m, Wu.MINA(m, Kk)))
      +f = FZ(d, hd, h2, z, room, U64.low(off), O, LOW(off, hO), Kp, hkd, a, ha, j)
      +g = Equal.trans(List<&2, U32>, List.take(&2, U32, D, Kp), List.take(&2, U32, D, Nat.min(m, Kk)), List.take(&2, U32, D, Kk), Equal.cong(Nat, List<&2, U32>, y => List.take(&2, U32, D, y), Kp, Nat.min(m, Kk), eK2), TKM(D, Kk))
      Equal.trans(Array<U32>, Dr.put_bytes(Y0.gbl(Dr.get_bytes(Kp, Dr.Gb{AZ(d, z), []}, U64.low(off))), a, j), Dr.put_bytes(List.take(&2, U32, D, Kp), a, j), Dr.put_bytes(List.take(&2, U32, D, Kk), a, j), f,
        Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(l, a, j), List.take(&2, U32, D, Kp), List.take(&2, U32, D, Kk), g))
    case False{}:
      +N = U32.to_nat(n)
      +O = U64.to_nat(off)
      +Kk = U32.to_nat(kk)
      +Kp = U32.to_nat(U64.clamp(U64.sub_sat(U64.from_u32(n), off), kk))
      +D = List.drop(&2, U32, z, O)
      +m = Pk.lenn(D)
      +eK = Equal.trans(Nat, Kp, Nat.min(U64.to_nat(U64.sub_sat(U64.from_u32(n), off)), Kk), Nat.min(Nat.sub(N, O), Kk), Wu.CLL(U64.sub_sat(U64.from_u32(n), off), kk),
        Equal.cong(Nat, Nat, y => Nat.min(y, Kk), U64.to_nat(U64.sub_sat(U64.from_u32(n), off)), Nat.sub(N, O), Wu.SUBS(U64.from_u32(n), off, N, O, Wu.FROM32(n), {==})))
      +eL = Equal.trans(Nat, Nat.sub(N, O), Nat.sub(Pk.lenn(z), O), m, Equal.cong(Nat, Nat, y => Nat.sub(y, O), N, Pk.lenn(z), hn), Equal.sym(Nat, m, Nat.sub(Pk.lenn(z), O), DRL(z, O)))
      +eS = SUBZ(N, O, hc)
      +eK0 = Equal.trans(Nat, Kp, Nat.min(Nat.sub(N, O), Kk), 0n, eK, Equal.cong(Nat, Nat, y => Nat.min(y, Kk), Nat.sub(N, O), 0n, eS))
      +eM = Equal.trans(Nat, m, Nat.sub(N, O), 0n, Equal.sym(Nat, Nat.sub(N, O), m, eL), eS)
      Equal.trans(Array<U32>, Dr.put_bytes(Y0.gbl(Dr.get_bytes(Kp, Dr.Gb{AZ(d, z), []}, U64.low(off))), a, j), a, Dr.put_bytes(List.take(&2, U32, D, Kk), a, j),
        Equal.cong(Nat, Array<U32>, y => Dr.put_bytes(Y0.gbl(Dr.get_bytes(y, Dr.Gb{AZ(d, z), []}, U64.low(off))), a, j), Kp, 0n, eK0),
        Equal.sym(Array<U32>, Dr.put_bytes(List.take(&2, U32, D, Kk), a, j), a, Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(l, a, j), List.take(&2, U32, D, Kk), [], TZ(D, Kk, eM))))

# the drive's clamped fill from off: z's bytes from off, at most kk
def FILLQ.s(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +off: U64.U64, +kk: U32, -a: Array<U32>, ha: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == a : Array<U32>}>, +j: U32)
    -> {Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(U64.clamp(U64.sub_sat(U64.from_u32(n), off), kk)), Dr.Gb{AZ(d, z), []}, U64.low(off))), a, j) == Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), a, j) : Array<U32>}:
  FQ.c(d, hd, h2, z, room, n, hn, off, kk, a, ha, j, Nat.is_lt(U64.to_nat(off), U32.to_nat(n)), {==})

# FILLZ and FILLQ for any array (the .s forms take it erased, as a tree)
def FILLZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(d)) == True{} : Bool}, +i: U32, +k: Nat, +hk: {Nat.is_lt(Pk.lenn(z), Nat.add(U32.to_nat(i), k)) == False{} : Bool}, a: Array<U32>, +j: U32)
    -> {Dr.put_bytes(Y0.gbl(Dr.get_bytes(k, Dr.Gb{AZ(d, z), []}, i)), a, j) == Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(i)), k), a, j) : Array<U32>}:
  FILLZ.s(d, hd, h2, z, room, i, k, hk, a, Gg.TOFS(a), j)

def FILLQ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +off: U64.U64, +kk: U32, a: Array<U32>, +j: U32)
    -> {Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(U64.clamp(U64.sub_sat(U64.from_u32(n), off), kk)), Dr.Gb{AZ(d, z), []}, U64.low(off))), a, j) == Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), a, j) : Array<U32>}:
  FILLQ.s(d, hd, h2, z, room, n, hn, off, kk, a, Gg.TOFS(a), j)

# a read of k at i is the slice of the whole read
def WIN(+S: Arr.D.BT, +n: U32, +i: U32, +k: Nat, +hk: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(i), k)) == False{} : Bool})
    -> {Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(S), []}, i)) == List.take(&2, U32, List.drop(&2, U32, Y0.gbl(Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(S), []}, 0)), U32.to_nat(i)), k) : List<&2, U32>}:
  +N = U32.to_nat(n)
  +I = U32.to_nat(i)
  +W = Y0.gbl(Dr.get_bytes(N, Dr.Gb{Arr.AR.toArr(S), []}, 0))
  +eA = Nt.uinj(adv(I, 0), i, ADV(I, 0, 0n, {==}, Wu.RWL(Nat.add(0n, I), I, Arr.C4.Nat.up(32n, 1n), True{}, {==}, Nt.u.val(i))))
  +e1 = Equal.trans(List<&2, U32>, Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(S), []}, i)), rd(S, k, i), rd(S, k, adv(I, 0)), GL(S, k, i),
    Equal.cong(U32, List<&2, U32>, p => rd(S, k, p), i, adv(I, 0), Equal.sym(U32, adv(I, 0), i, eA)))
  +e2 = Equal.sym(List<&2, U32>, List.take(&2, U32, rd(S, Nat.sub(N, I), adv(I, 0)), k), rd(S, k, adv(I, 0)), TK(S, Nat.sub(N, I), k, adv(I, 0), SUBLE(I, N, k, hk)))
  +e3 = Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, k), rd(S, Nat.sub(N, I), adv(I, 0)), List.drop(&2, U32, rd(S, N, 0), I), Equal.sym(List<&2, U32>, List.drop(&2, U32, rd(S, N, 0), I), rd(S, Nat.sub(N, I), adv(I, 0)), DR(S, N, I, 0)))
  +e4 = Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, List.drop(&2, U32, l, I), k), rd(S, N, 0), W, Equal.sym(List<&2, U32>, W, rd(S, N, 0), GL(S, N, 0)))
  Equal.trans(List<&2, U32>, Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(S), []}, i)), rd(S, k, adv(I, 0)), List.take(&2, U32, List.drop(&2, U32, W, I), k), e1,
    Equal.trans(List<&2, U32>, rd(S, k, adv(I, 0)), List.take(&2, U32, rd(S, Nat.sub(N, I), adv(I, 0)), k), List.take(&2, U32, List.drop(&2, U32, W, I), k), e2,
      Equal.trans(List<&2, U32>, List.take(&2, U32, rd(S, Nat.sub(N, I), adv(I, 0)), k), List.take(&2, U32, List.drop(&2, U32, rd(S, N, 0), I), k), List.take(&2, U32, List.drop(&2, U32, W, I), k), e3, e4)))

# a read of k has k bytes
def WLEN(+S: Arr.D.BT, +k: Nat, +i: U32) -> {Pk.lenn(Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(S), []}, i))) == k : Nat}:
  Equal.trans(Nat, Pk.lenn(Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(S), []}, i))), Pk.lenn(rd(S, k, i)), k,
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Y0.gbl(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(S), []}, i)), rd(S, k, i), GL(S, k, i)),
    RL(S, k, i))

# put_bytes into a fresh array packs
def DPB0(xs: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}) -> {Dr.put_bytes(xs, Array.new(U32, d, 0), 0) == Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))) : Array<U32>}:
  Equal.trans(Array<U32>, Dr.put_bytes(xs, Array.new(U32, d, 0), 0), Dr.put_bytes(xs, Arr.AR.toArr(Pk.Zt(d)), 0), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))),
    Equal.cong(Array<U32>, Array<U32>, a => Dr.put_bytes(xs, a, 0), Array.new(U32, d, 0), Arr.AR.toArr(Pk.Zt(d)), Pk.Zt.new(d)),
    Gf.DPBS(xs, d, hd, h2, [], 0, {==}, hb))
