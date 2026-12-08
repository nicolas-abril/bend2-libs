# The top lemmas' arithmetic (PROOF-PLAN.md, "Top"): Nat order facts, the
# bit lengths of a stream, the depth inflate sizes its output by, and the
# input bytes as the reader's segment.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./link.bend as Lk
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./sink.bend as Sk
import ../roundtrip.bend as R
import ../../byte-words/words.bend as Words

# Order
# -----
# "a >= b" is written is_lt(a, b) == False

def ge.s(+x: Nat, +k: Nat, h: {Nat.is_lt(x, k) == False{} : Bool}) -> {Nat.is_lt(1n+x, k) == False{} : Bool}:
  match x k:
    case 0n 0n:
      {==}
    case 0n 1n+(+j):
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+j) == False{} : Bool}, h)
    case 1n+(+y) 0n:
      {==}
    case 1n+(+y) 1n+(+j):
      ge.s(y, j, h)

# b >= k gives a + b >= k
def ge.addl(+a: Nat, +b: Nat, +k: Nat, h: {Nat.is_lt(b, k) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), k) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+c):
      ge.s(Nat.add(c, b), k, ge.addl(c, b, k, h))

# a >= c and b >= d give a + b >= c + d
def ge.add2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: {Nat.is_lt(a, c) == False{} : Bool}, h2: {Nat.is_lt(b, d) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Nat.add(c, d)) == False{} : Bool}:
  match a c:
    case 0n 0n:
      h2
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.tf({Nat.is_lt(b, Nat.add(1n+y, d)) == False{} : Bool}, h1)
    case 1n+(+x) 0n:
      ge.addl(1n+x, b, d, h2)
    case 1n+(+x) 1n+(+y):
      ge.add2(x, b, y, d, h1, h2)

# a >= b >= c
def ge.trans(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, b) == False{} : Bool}, h2: {Nat.is_lt(b, c) == False{} : Bool}) -> {Nat.is_lt(a, c) == False{} : Bool}:
  match a b c:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+(+z):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+z) == False{} : Bool}, h2)
    case 0n 1n+(+y) 0n:
      {==}
    case 0n 1n+(+y) 1n+(+z):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+z) == False{} : Bool}, h1)
    case 1n+(+x) 0n 0n:
      {==}
    case 1n+(+x) 0n 1n+(+z):
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n+z) == False{} : Bool}, h2)
    case 1n+(+x) 1n+(+y) 0n:
      {==}
    case 1n+(+x) 1n+(+y) 1n+(+z):
      ge.trans(x, y, z, h1, h2)

# b >= 1 + a gives a < b
def lt.of.ge(+a: Nat, +b: Nat, h: {Nat.is_lt(b, 1n+a) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 0n) == True{} : Bool}, h)
    case 1n+(+x) 1n+(+y):
      lt.of.ge(x, y, h)

# a < a + 1 + k
def lt.addk(+a: Nat, +k: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n+k)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+b):
      lt.addk(b, k)

# a + (b + c) == b + (a + c)
def add.lsw(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+x):
      Equal.trans(Nat, 1n+Nat.add(x, Nat.add(b, c)), 1n+Nat.add(b, Nat.add(x, c)), Nat.add(b, 1n+Nat.add(x, c)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(x, Nat.add(b, c)), Nat.add(b, Nat.add(x, c)), add.lsw(x, b, c)),
        Equal.sym(Nat, Nat.add(b, 1n+Nat.add(x, c)), 1n+Nat.add(b, Nat.add(x, c)), Arr.C4.Nat.add_succ(b, Nat.add(x, c))))

def d8(+n: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(n)))

# d8 a >= d8 b gives a >= b
def d8.ge(+a: Nat, +b: Nat, h: {Nat.is_lt(d8(a), d8(b)) == False{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  +e1 = Arr.BP.dbl.lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)))
  +e2 = Arr.BP.dbl.lt(Nat.double(a), Nat.double(b))
  +e3 = Arr.BP.dbl.lt(a, b)
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(Nat.double(a), Nat.double(b)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(a, b), e3),
    Equal.trans(Bool, Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(Nat.double(a), Nat.double(b)), e2),
      Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(d8(a), d8(b)), False{}, Equal.sym(Bool, Nat.is_lt(d8(a), d8(b)), Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), e1), h)))

# d8 (a + b) == d8 a + d8 b
def d8.add(+a: Nat, +b: Nat) -> {d8(Nat.add(a, b)) == Nat.add(d8(a), d8(b)) : Nat}:
  +e1 = Arr.C4.Nat.double_add(a, b)
  +e2 = Arr.C4.Nat.double_add(Nat.double(a), Nat.double(b))
  +e3 = Arr.C4.Nat.double_add(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)))
  Equal.trans(Nat, d8(Nat.add(a, b)), Nat.double(Nat.double(Nat.add(Nat.double(a), Nat.double(b)))), Nat.add(d8(a), d8(b)),
    Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), e1),
    Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Nat.double(a), Nat.double(b)))), Nat.double(Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)))), Nat.add(d8(a), d8(b)),
      Equal.cong(Nat, Nat, z => Nat.double(z), Nat.double(Nat.add(Nat.double(a), Nat.double(b))), Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), e2), e3))

# Bit lengths
# -----------

def blen.app(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {S.blen(S.app(xs, ys)) == Nat.add(S.blen(xs), S.blen(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.app(t, ys)), Nat.add(S.blen(t), S.blen(ys)), blen.app(t, ys))

def blen.bb(+bs: List<&2, U32>) -> {S.blen(S.bbits(bs)) == d8(Pk.lenn(bs)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.cong(Nat, Nat, z => 8n+z, S.blen(S.bbits(t)), d8(Pk.lenn(t)), blen.bb(t))

def lenb.lenn(+bs: List<&2, U32>) -> {St.lenb(bs) == Pk.lenn(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, St.lenb(t), Pk.lenn(t), lenb.lenn(t))

def bl.pick(b: Bool, +xs: List<&2, Bool>, +ys: List<&2, Bool>, +n: Nat, +hx: {S.blen(xs) == n : Nat}, +hy: {S.blen(ys) == n : Nat}) -> {S.blen(Bool.pick(List<&2, Bool>, b, xs, ys)) == n : Nat}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def blen.msb(p: Nat, +c: Nat) -> {S.blen(S.msb(p, c)) == p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      bl.pick(Nat.is_lt(c, S.p2(q)), Con{False{}, S.msb(q, c)}, Con{True{}, S.msb(q, Nat.sub(c, S.p2(q)))}, 1n+q,
        Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.msb(q, c)), q, blen.msb(q, c)),
        Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.msb(q, Nat.sub(c, S.p2(q)))), q, blen.msb(q, Nat.sub(c, S.p2(q)))))

# the tokens and end of block take at least the end-of-block code's bits
def encts.ge(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> {Nat.is_lt(S.blen(St.encts(lit, dst, ts)), S.nth(lit, 256n)) == False{} : Bool}:
  match ts:
    case Nil{}:
      +N = S.nth(lit, 256n)
      Equal.trans(Bool, Nat.is_lt(S.blen(S.hbits(lit, 256n)), N), Nat.is_lt(N, N), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), S.blen(S.hbits(lit, 256n)), N, blen.msb(N, S.hcode(lit, 256n))), Pk.lt.irrefl(N))
    case Con{+t, +r}:
      +N = S.nth(lit, 256n)
      +A = St.enct(lit, dst, t)
      +B = St.encts(lit, dst, r)
      Equal.trans(Bool, Nat.is_lt(S.blen(S.app(A, B)), N), Nat.is_lt(Nat.add(S.blen(A), S.blen(B)), N), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), S.blen(S.app(A, B)), Nat.add(S.blen(A), S.blen(B)), blen.app(A, B)),
        ge.addl(S.blen(A), S.blen(B), N, encts.ge(lit, dst, r)))

# every block is at least 8 bits
def encb.ge(+fin: Bool, +o: Nat, +b: St.Blk) -> {Nat.is_lt(S.blen(St.encb(fin, o, b)), 8n) == False{} : Bool}:
  match b:
    case St.BS{+bs}:
      +Z = S.zeros(St.pad(Nat.add(o, 3n)))
      +Y = S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs)))
      Equal.trans(Bool, Nat.is_lt(S.blen(S.app(Z, Y)), 5n), Nat.is_lt(Nat.add(S.blen(Z), S.blen(Y)), 5n), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 5n), S.blen(S.app(Z, Y)), Nat.add(S.blen(Z), S.blen(Y)), blen.app(Z, Y)),
        ge.addl(S.blen(Z), S.blen(Y), 5n, {==}))
    case St.BF{+ts}:
      ge.trans(S.blen(St.encts(St.fixlit(), St.fixdst(), ts)), S.nth(St.fixlit(), 256n), 5n, encts.ge(St.fixlit(), St.fixdst(), ts), {==})
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# Stored streams
# --------------

def allS(+fs: List<&2, St.Fb>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          match b:
            case St.BS{+bs}:
              allS(r)
            case St.BF{+ts}:
              False{}
            case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
              False{}

# a stored stream's bytes: five header bytes and the data per block
def sbl(+fs: List<&2, St.Fb>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          match b:
            case St.BS{+bs}:
              Nat.add(5n+St.lenb(bs), sbl(r))
            case St.BF{+ts}:
              0n
            case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
              0n

# five per block
def ov(+fs: List<&2, St.Fb>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{+f, +r}:
      5n+ov(r)

def modg(m: Nat, +d: Nat) -> {Nat.mod.go(Nat.divmod.go(Nat.add(d8(m), 10n), 7n, d, 0n)) == 2n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      modg(q, 1n+d)

# a stored header from a byte boundary pads five bits
def pad5(+m: Nat) -> {St.pad(Nat.add(d8(m), 3n)) == 5n : Nat}:
  Equal.trans(Nat, Nat.sub(7n, Nat.mod(Nat.add(Nat.add(d8(m), 3n), 7n), 8n)), Nat.sub(7n, Nat.mod(Nat.add(d8(m), 10n), 8n)), 5n,
    Equal.cong(Nat, Nat, z => Nat.sub(7n, Nat.mod(z, 8n)), Nat.add(Nat.add(d8(m), 3n), 7n), Nat.add(d8(m), 10n), Arr.C4.Nat.add_assoc(d8(m), 3n, 7n)),
    Equal.cong(Nat, Nat, z => Nat.sub(7n, z), Nat.mod(Nat.add(d8(m), 10n), 8n), 2n, modg(m, 0n)))

# a stored block from a byte boundary is 5 + L bytes
def ebs(+fin: Bool, +m: Nat, +bs: List<&2, U32>) -> {S.blen(St.encb(fin, d8(m), St.BS{bs})) == d8(5n+St.lenb(bs)) : Nat}:
  +Z = S.zeros(St.pad(Nat.add(d8(m), 3n)))
  +Y = S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs)))
  +e1 = Equal.cong(Nat, Nat, z => 3n+z, S.blen(S.app(Z, Y)), Nat.add(S.blen(Z), S.blen(Y)), blen.app(Z, Y))
  +e2 = Equal.cong(Nat, Nat, z => 3n+Nat.add(z, S.blen(Y)), S.blen(Z), St.pad(Nat.add(d8(m), 3n)), RB.zeros.len(St.pad(Nat.add(d8(m), 3n))))
  +e3 = Equal.cong(Nat, Nat, z => 3n+Nat.add(z, S.blen(Y)), St.pad(Nat.add(d8(m), 3n)), 5n, pad5(m))
  +e4 = Equal.cong(Nat, Nat, z => 40n+z, S.blen(S.bbits(bs)), d8(Pk.lenn(bs)), blen.bb(bs))
  +e5 = Equal.cong(Nat, Nat, z => 40n+d8(z), Pk.lenn(bs), St.lenb(bs), Equal.sym(Nat, St.lenb(bs), Pk.lenn(bs), lenb.lenn(bs)))
  Equal.trans(Nat, 3n+S.blen(S.app(Z, Y)), 3n+Nat.add(S.blen(Z), S.blen(Y)), d8(5n+St.lenb(bs)), e1,
    Equal.trans(Nat, 3n+Nat.add(S.blen(Z), S.blen(Y)), 3n+Nat.add(St.pad(Nat.add(d8(m), 3n)), S.blen(Y)), d8(5n+St.lenb(bs)), e2,
      Equal.trans(Nat, 3n+Nat.add(St.pad(Nat.add(d8(m), 3n)), S.blen(Y)), 40n+S.blen(S.bbits(bs)), d8(5n+St.lenb(bs)), e3,
        Equal.trans(Nat, 40n+S.blen(S.bbits(bs)), 40n+d8(Pk.lenn(bs)), d8(5n+St.lenb(bs)), e4, e5))))

# a stored stream from a byte boundary is sbl bytes
def encS.len(+fs: List<&2, St.Fb>, +m: Nat, +hs: {allS(fs) == True{} : Bool}) -> {S.blen(St.enc(fs, d8(m))) == d8(sbl(fs)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          match b:
            case St.BS{+bs}:
              +E = St.encb(fin, d8(m), St.BS{bs})
              +L5 : Nat = 5n+St.lenb(bs)
              +m2 = Nat.add(m, L5)
              +eo = Equal.trans(Nat, Nat.add(d8(m), S.blen(E)), Nat.add(d8(m), d8(L5)), d8(m2),
                Equal.cong(Nat, Nat, z => Nat.add(d8(m), z), S.blen(E), d8(L5), ebs(fin, m, bs)),
                Equal.sym(Nat, d8(m2), Nat.add(d8(m), d8(L5)), d8.add(m, L5)))
              +R2 = St.enc(r, Nat.add(d8(m), S.blen(E)))
              Equal.trans(Nat, S.blen(S.app(E, R2)), Nat.add(S.blen(E), S.blen(R2)), d8(sbl(Con{St.Fb{fin, St.BS{bs}}, r})), blen.app(E, R2),
                Equal.trans(Nat, Nat.add(S.blen(E), S.blen(R2)), Nat.add(d8(L5), S.blen(R2)), d8(sbl(Con{St.Fb{fin, St.BS{bs}}, r})),
                  Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(R2)), S.blen(E), d8(L5), ebs(fin, m, bs)),
                  Equal.trans(Nat, Nat.add(d8(L5), S.blen(R2)), Nat.add(d8(L5), S.blen(St.enc(r, d8(m2)))), d8(sbl(Con{St.Fb{fin, St.BS{bs}}, r})),
                    Equal.cong(Nat, Nat, z => Nat.add(d8(L5), S.blen(St.enc(r, z))), Nat.add(d8(m), S.blen(E)), d8(m2), eo),
                    Equal.trans(Nat, Nat.add(d8(L5), S.blen(St.enc(r, d8(m2)))), Nat.add(d8(L5), d8(sbl(r))), d8(sbl(Con{St.Fb{fin, St.BS{bs}}, r})),
                      Equal.cong(Nat, Nat, z => Nat.add(d8(L5), z), S.blen(St.enc(r, d8(m2))), d8(sbl(r)), encS.len(r, m2, hs)),
                      Equal.sym(Nat, d8(Nat.add(L5, sbl(r))), Nat.add(d8(L5), d8(sbl(r))), d8.add(L5, sbl(r)))))))
            case St.BF{+ts}:
              Arr.C1.Bool.clash.ft({S.blen(St.enc(Con{St.Fb{fin, St.BF{ts}}, r}, d8(m))) == d8(sbl(Con{St.Fb{fin, St.BF{ts}}, r})) : Nat}, hs)
            case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
              Arr.C1.Bool.clash.ft({S.blen(St.enc(Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, d8(m))) == d8(sbl(Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r})) : Nat}, hs)

def onto.len(+bs: List<&2, U32>, +os: List<&2, U32>) -> {Pk.lenn(St.onto(bs, os)) == Nat.add(St.lenb(bs), Pk.lenn(os)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.trans(Nat, Pk.lenn(St.onto(t, Con{b, os})), Nat.add(St.lenb(t), 1n+Pk.lenn(os)), 1n+Nat.add(St.lenb(t), Pk.lenn(os)), onto.len(t, Con{b, os}), Arr.C4.Nat.add_succ(St.lenb(t), Pk.lenn(os)))

# a stored stream's bytes are its header bytes and its output
def sbl.sem(+fs: List<&2, St.Fb>, +h: List<&2, U32>, +hs: {allS(fs) == True{} : Bool}) -> {Nat.add(sbl(fs), Pk.lenn(h)) == Nat.add(ov(fs), Pk.lenn(St.sem(fs, h))) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          match b:
            case St.BS{+bs}:
              +L = St.lenb(bs)
              +Sr = sbl(r)
              +H = Pk.lenn(h)
              +e1 = Arr.C4.Nat.add_assoc(L, Sr, H)
              +e2 = add.lsw(L, Sr, H)
              +e3 = Equal.cong(Nat, Nat, z => Nat.add(Sr, z), Nat.add(L, H), Pk.lenn(St.onto(bs, h)), Equal.sym(Nat, Pk.lenn(St.onto(bs, h)), Nat.add(L, H), onto.len(bs, h)))
              +e4 = sbl.sem(r, St.onto(bs, h), hs)
              Equal.cong(Nat, Nat, z => 5n+z, Nat.add(Nat.add(L, Sr), H), Nat.add(ov(r), Pk.lenn(St.sem(r, St.onto(bs, h)))),
                Equal.trans(Nat, Nat.add(Nat.add(L, Sr), H), Nat.add(L, Nat.add(Sr, H)), Nat.add(ov(r), Pk.lenn(St.sem(r, St.onto(bs, h)))), e1,
                  Equal.trans(Nat, Nat.add(L, Nat.add(Sr, H)), Nat.add(Sr, Nat.add(L, H)), Nat.add(ov(r), Pk.lenn(St.sem(r, St.onto(bs, h)))), e2,
                    Equal.trans(Nat, Nat.add(Sr, Nat.add(L, H)), Nat.add(Sr, Pk.lenn(St.onto(bs, h))), Nat.add(ov(r), Pk.lenn(St.sem(r, St.onto(bs, h)))), e3, e4))))
            case St.BF{+ts}:
              Arr.C1.Bool.clash.ft({Nat.add(sbl(Con{St.Fb{fin, St.BF{ts}}, r}), Pk.lenn(h)) == Nat.add(ov(Con{St.Fb{fin, St.BF{ts}}, r}), Pk.lenn(St.sem(Con{St.Fb{fin, St.BF{ts}}, r}, h))) : Nat}, hs)
            case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
              Arr.C1.Bool.clash.ft({Nat.add(sbl(Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}), Pk.lenn(h)) == Nat.add(ov(Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}), Pk.lenn(St.sem(Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, h))) : Nat}, hs)

# bytes whose bits are a stored stream then at most 8 more bits number at
# most sbl + 1
def ST.len(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, +hs: {allS(fs) == True{} : Bool}, +hP: {Nat.is_lt(8n, S.blen(Pd)) == False{} : Bool}) -> {Nat.is_lt(1n+sbl(fs), Pk.lenn(z)) == False{} : Bool}:
  +D = d8(sbl(fs))
  +X = S.blen(Pd)
  +eA = Equal.trans(Nat, d8(Pk.lenn(z)), S.blen(S.bbits(z)), Nat.add(S.blen(St.enc(fs, 0n)), X), Equal.sym(Nat, S.blen(S.bbits(z)), d8(Pk.lenn(z)), blen.bb(z)),
    Equal.trans(Nat, S.blen(S.bbits(z)), S.blen(S.app(St.enc(fs, 0n), Pd)), Nat.add(S.blen(St.enc(fs, 0n)), X), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(z), S.app(St.enc(fs, 0n), Pd), hz), blen.app(St.enc(fs, 0n), Pd)))
  +eB = Equal.trans(Nat, d8(Pk.lenn(z)), Nat.add(S.blen(St.enc(fs, 0n)), X), Nat.add(X, D), eA,
    Equal.trans(Nat, Nat.add(S.blen(St.enc(fs, 0n)), X), Nat.add(D, X), Nat.add(X, D), Equal.cong(Nat, Nat, w => Nat.add(w, X), S.blen(St.enc(fs, 0n)), D, encS.len(fs, 0n, hs)), Arr.C4.Nat.add_comm(D, X)))
  +g = ge.add2(8n, D, X, D, hP, Pk.lt.irrefl(D))
  +g2 = Equal.trans(Bool, Nat.is_lt(d8(1n+sbl(fs)), d8(Pk.lenn(z))), Nat.is_lt(Nat.add(8n, D), Nat.add(X, D)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(8n, D), w), d8(Pk.lenn(z)), Nat.add(X, D), eB), g)
  d8.ge(1n+sbl(fs), Pk.lenn(z), g2)

# The input's bound
# -----------------

def f5(+m: Nat) -> Nat:
  match m:
    case 0n:
      0n
    case 1n+(+p):
      5n+f5(p)

def mulm2(+q: Nat, +W: Nat, +c: Nat, +hW: {Nat.is_lt(W, c) == False{} : Bool}) -> {Nat.is_lt(Nat.mul(q, W), Nat.mul(q, c)) == False{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+(+r):
      ge.add2(W, Nat.mul(r, W), c, Nat.mul(r, c), hW, mulm2(r, W, c, hW))

def f5le(+q: Nat) -> {Nat.is_lt(Nat.mul(q, 28n), f5(q)) == False{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+(+r):
      ge.addl(23n, Nat.mul(r, 28n), f5(r), f5le(r))

# 22 + 5 (1 + q) < (1 + q) W for W >= 28
def Q5(+q: Nat, +W: Nat, hW: {Nat.is_lt(W, 28n) == False{} : Bool}) -> {Nat.is_lt(Nat.add(22n, f5(1n+q)), Nat.mul(1n+q, W)) == True{} : Bool}:
  +b = Nat.mul(1n+q, 28n)
  +hab = Rd.ge.lt(Nat.mul(q, 28n), f5(q), f5le(q))
  Rd.lt.le(b, Nat.add(22n, f5(1n+q)), Nat.mul(1n+q, W), hab, Rd.ge.lt(Nat.mul(1n+q, W), b, mulm2(1n+q, W, 28n, hW)))

# Q blocks of W >= 28 bytes within M <= P bytes: 22 + 5 Q < P
def QB(+Q: Nat, +W: Nat, hW: {Nat.is_lt(W, 28n) == False{} : Bool}, +M: Nat, hM: {Nat.is_lt(M, Nat.mul(Q, W)) == False{} : Bool}, +P: Nat, hMP: {Nat.is_lt(M, 1n+P) == True{} : Bool}, h22: {Nat.is_lt(22n, P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(22n, f5(Q)), P) == True{} : Bool}:
  match Q:
    case 0n:
      h22
    case 1n+(+q):
      +a1 = Q5(q, W, hW)
      +a2 = Rd.lt.le(Nat.mul(1n+q, W), Nat.add(22n, f5(1n+q)), M, a1, Rd.ge.lt(M, Nat.mul(1n+q, W), hM))
      Rd.lt.le(M, Nat.add(22n, f5(1n+q)), P, a2, hMP)

# X <= 6 + F + M, M <= P and 22 + F < P give X + 16 < 2 P
def GB(+P: Nat, +X: Nat, +F: Nat, +M: Nat, h1: {Nat.is_lt(6n+Nat.add(F, M), X) == False{} : Bool}, h2: {Nat.is_lt(M, 1n+P) == True{} : Bool}, h3: {Nat.is_lt(Nat.add(22n, F), P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 16n), Nat.double(P)) == True{} : Bool}:
  +Y = Nat.add(F, M)
  +B = Nat.add(Nat.add(22n, F), M)
  +g1 = ge.add2(6n+Y, 16n, X, 16n, h1, Pk.lt.irrefl(16n))
  +s1 = Equal.trans(Bool, Nat.is_lt(6n+Nat.add(16n, Y), Nat.add(X, 16n)), Nat.is_lt(6n+Nat.add(Y, 16n), Nat.add(X, 16n)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(6n+z, Nat.add(X, 16n)), Nat.add(16n, Y), Nat.add(Y, 16n), Equal.sym(Nat, Nat.add(Y, 16n), Nat.add(16n, Y), Arr.C4.Nat.add_comm(Y, 16n))), g1)
  +g2 = ge.add2(P, P, 1n+Nat.add(22n, F), M, Sk.lt.nsucc(Nat.add(22n, F), P, h3), Arr.BP.lt.succ.flip(M, P, h2))
  +s2 = lt.of.ge(B, Nat.add(P, P), g2)
  +s3 = Equal.trans(Bool, Nat.is_lt(B, Nat.double(P)), Nat.is_lt(B, Nat.add(P, P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(B, z), Nat.double(P), Nat.add(P, P), Arr.V.Dbl.add(P)), s2)
  Arr.BP.le.lt.trans(Nat.add(X, 16n), B, Nat.double(P), s1, s3)

def GBd(+d: Nat, +X: Nat, +F: Nat, +M: Nat, h1: {Nat.is_lt(6n+Nat.add(F, M), X) == False{} : Bool}, h2: {Nat.is_lt(M, 1n+Arr.AR.P2(1n+d)) == True{} : Bool}, h3: {Nat.is_lt(Nat.add(22n, F), Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 16n), Lk.Bd(d)) == True{} : Bool}:
  GB(Arr.AR.P2(1n+d), X, F, M, h1, h2, h3)

# M <= 2^(1 + d) and 1024 <= 2^(1 + d) give M + 1024 <= 2^(2 + d)
def M1024(+d: Nat, +M: Nat, h: {Nat.is_lt(M, 1n+Arr.AR.P2(1n+d)) == True{} : Bool}, h1: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(M, 1024n), 1n+Arr.AR.P2(1n+1n+d)) == True{} : Bool}:
  +P = Arr.AR.P2(1n+d)
  +g = ge.add2(P, P, M, 1024n, Arr.BP.lt.succ.flip(M, P, h), Sk.lt.nsucc(1023n, P, h1))
  +s = Rd.ge.lt(Nat.add(P, P), Nat.add(M, 1024n), g)
  Equal.trans(Bool, Nat.is_lt(Nat.add(M, 1024n), 1n+Nat.double(P)), Nat.is_lt(Nat.add(M, 1024n), 1n+Nat.add(P, P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(M, 1024n), 1n+z), Nat.double(P), Nat.add(P, P), Arr.V.Dbl.add(P)), s)

# The output's depth
# ------------------

def p2lt(+a: Nat, +b: Nat) -> {Nat.is_lt(Arr.AR.P2(a), Arr.AR.P2(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Arr.AR.P2(a), Arr.AR.P2(b)), Nat.cmp(a, b), Sk.p2.cmp(a, b))

# 2^j >= need is not (2^j < G) for G = need
def ucmp.g(+j: Nat, +need: U32, +G: Nat, +hj: {Nat.is_lt(j, 32n) == True{} : Bool}, +hG: {U32.to_nat(need) == G : Nat}) -> {U32.is_ge(Arr.AR.A.pow(j), need) == Bool.not(Nat.is_lt(Arr.AR.P2(j), G)) : Bool}:
  +x = Arr.AR.A.pow(j)
  +e1 = Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(x, need), Nat.cmp(U32.to_nat(x), U32.to_nat(need)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(need)), U32.cmp(x, need), Arr.BP.U.cmp(x, need)))
  +e2 = Equal.cong(Nat, Bool, z => Cmp.is_ge(Nat.cmp(z, U32.to_nat(need))), U32.to_nat(x), Arr.AR.P2(j), Arr.AR.pow.val(j, hj))
  +e3 = Equal.cong(Nat, Bool, z => Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), z)), U32.to_nat(need), G, hG)
  Equal.trans(Bool, U32.is_ge(x, need), Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(need))), Bool.not(Nat.is_lt(Arr.AR.P2(j), G)), e1,
    Equal.trans(Bool, Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(need))), Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), U32.to_nat(need))), Bool.not(Nat.is_lt(Arr.AR.P2(j), G)), e2,
      Equal.trans(Bool, Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), U32.to_nat(need))), Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), G)), Bool.not(Nat.is_lt(Arr.AR.P2(j), G)), e3, Sk.cmp.ge(Nat.cmp(Arr.AR.P2(j), G)))))

# fit's loop from depth k <= E, with 2^E >= G = need and fuel to reach E:
# it stops at a depth <= E ...
def FG.le(n: Nat, +K: U32, +k: Nat, +E: Nat, +need: U32, +G: Nat, +hK: {U32.to_nat(K) == k : Nat}, ok: Bool, +eok: {ok == Bool.not(Nat.is_lt(Arr.AR.P2(k), G)) : Bool}, +hG: {U32.to_nat(need) == G : Nat}, +hke: {Nat.is_lt(E, k) == False{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}, +hf: {Nat.is_lt(E, 1n+Nat.add(n, k)) == True{} : Bool}, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}) -> {Nat.is_lt(E, U32.to_nat(Words.fit(n, K, need, ok))) == False{} : Bool}:
  match n ok:
    case 0n True{}:
      Equal.trans(Bool, Nat.is_lt(E, U32.to_nat(K)), Nat.is_lt(E, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, z), U32.to_nat(K), k, hK), hke)
    case 1n+(+p) True{}:
      Equal.trans(Bool, Nat.is_lt(E, U32.to_nat(K)), Nat.is_lt(E, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, z), U32.to_nat(K), k, hK), hke)
    case 0n False{}:
      Equal.trans(Bool, Nat.is_lt(E, U32.to_nat(K)), Nat.is_lt(E, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, z), U32.to_nat(K), k, hK), hke)
    case 1n+(+p) False{}:
      +hlt0 = Sk.not.f(Nat.is_lt(Arr.AR.P2(k), G), eok)
      +hpp = Rd.lt.le(G, Arr.AR.P2(k), Arr.AR.P2(E), hlt0, Rd.ge.lt(Arr.AR.P2(E), G, hGE))
      +hlt = Equal.trans(Bool, Nat.is_lt(k, E), Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), True{}, Equal.sym(Bool, Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), Nat.is_lt(k, E), p2lt(k, E)), hpp)
      +he2 = Arr.BP.lt.trans(E, 32n, Arr.C4.Nat.up(32n, 1n), hE, Sk.self.up(32n))
      +hk1 = Sk.succ.gen(K, k, hK, Sk.lt.st(k, E, Arr.C4.Nat.up(32n, 1n), hlt, he2))
      +hj = Sk.lt.st(k, E, 32n, hlt, hE)
      +ok2 = U32.is_ge(U32.shln(1, U32.to_nat((K + 1 : U32))), need)
      +q1 = Equal.cong(Nat, Bool, z => U32.is_ge(U32.shln(1, z), need), U32.to_nat((K + 1 : U32)), 1n+k, hk1)
      +q2 = Equal.cong(U32, Bool, w => U32.is_ge(w, need), U32.shln(1, 1n+k), Arr.AR.A.pow(1n+k), Sk.shln1(1n+k))
      +eok2 = Equal.trans(Bool, ok2, U32.is_ge(U32.shln(1, 1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q1,
        Equal.trans(Bool, U32.is_ge(U32.shln(1, 1n+k), need), U32.is_ge(Arr.AR.A.pow(1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q2, ucmp.g(1n+k, need, G, hj, hG)))
      +hf2 = Equal.trans(Bool, Nat.is_lt(E, 1n+Nat.add(p, 1n+k)), Nat.is_lt(E, 2n+Nat.add(p, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, 1n+z), Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)), hf)
      FG.le(p, (K + 1 : U32), 1n+k, E, need, G, hk1, ok2, eok2, hG, Sk.lt.nsucc(k, E, hlt), hGE, hf2, hE)

# ... and 2^depth >= G
def FG.ge(n: Nat, +K: U32, +k: Nat, +E: Nat, +need: U32, +G: Nat, +hK: {U32.to_nat(K) == k : Nat}, ok: Bool, +eok: {ok == Bool.not(Nat.is_lt(Arr.AR.P2(k), G)) : Bool}, +hG: {U32.to_nat(need) == G : Nat}, +hke: {Nat.is_lt(E, k) == False{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}, +hf: {Nat.is_lt(E, 1n+Nat.add(n, k)) == True{} : Bool}, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(U32.to_nat(Words.fit(n, K, need, ok))), G) == False{} : Bool}:
  match n ok:
    case 0n True{}:
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(U32.to_nat(K)), G), Nat.is_lt(Arr.AR.P2(k), G), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(z), G), U32.to_nat(K), k, hK), Sk.not.t(Nat.is_lt(Arr.AR.P2(k), G), eok))
    case 1n+(+p) True{}:
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(U32.to_nat(K)), G), Nat.is_lt(Arr.AR.P2(k), G), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(z), G), U32.to_nat(K), k, hK), Sk.not.t(Nat.is_lt(Arr.AR.P2(k), G), eok))
    case 0n False{}:
      +ek = Sk.antisym(k, E, Arr.BP.lt.succ.flip(E, k, hf), hke)
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(U32.to_nat(K)), G), Nat.is_lt(Arr.AR.P2(E), G), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(z), G), U32.to_nat(K), E, Equal.trans(Nat, U32.to_nat(K), k, E, hK, ek)), hGE)
    case 1n+(+p) False{}:
      +hlt0 = Sk.not.f(Nat.is_lt(Arr.AR.P2(k), G), eok)
      +hpp = Rd.lt.le(G, Arr.AR.P2(k), Arr.AR.P2(E), hlt0, Rd.ge.lt(Arr.AR.P2(E), G, hGE))
      +hlt = Equal.trans(Bool, Nat.is_lt(k, E), Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), True{}, Equal.sym(Bool, Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), Nat.is_lt(k, E), p2lt(k, E)), hpp)
      +he2 = Arr.BP.lt.trans(E, 32n, Arr.C4.Nat.up(32n, 1n), hE, Sk.self.up(32n))
      +hk1 = Sk.succ.gen(K, k, hK, Sk.lt.st(k, E, Arr.C4.Nat.up(32n, 1n), hlt, he2))
      +hj = Sk.lt.st(k, E, 32n, hlt, hE)
      +ok2 = U32.is_ge(U32.shln(1, U32.to_nat((K + 1 : U32))), need)
      +q1 = Equal.cong(Nat, Bool, z => U32.is_ge(U32.shln(1, z), need), U32.to_nat((K + 1 : U32)), 1n+k, hk1)
      +q2 = Equal.cong(U32, Bool, w => U32.is_ge(w, need), U32.shln(1, 1n+k), Arr.AR.A.pow(1n+k), Sk.shln1(1n+k))
      +eok2 = Equal.trans(Bool, ok2, U32.is_ge(U32.shln(1, 1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q1,
        Equal.trans(Bool, U32.is_ge(U32.shln(1, 1n+k), need), U32.is_ge(Arr.AR.A.pow(1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q2, ucmp.g(1n+k, need, G, hj, hG)))
      +hf2 = Equal.trans(Bool, Nat.is_lt(E, 1n+Nat.add(p, 1n+k)), Nat.is_lt(E, 2n+Nat.add(p, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, 1n+z), Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)), hf)
      FG.ge(p, (K + 1 : U32), 1n+k, E, need, G, hk1, ok2, eok2, hG, Sk.lt.nsucc(k, E, hlt), hGE, hf2, hE)

def eok0(+need: U32, +G: Nat, +hG: {U32.to_nat(need) == G : Nat}) -> {U32.is_le(need, 1) == Bool.not(Nat.is_lt(Arr.AR.P2(0n), G)) : Bool}:
  +a1 = Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(need, 1), Nat.cmp(U32.to_nat(need), U32.to_nat(1)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(need), U32.to_nat(1)), U32.cmp(need, 1), Arr.BP.U.cmp(need, 1)))
  +a2 = Equal.cong(Nat, Bool, z => Cmp.is_le(Nat.cmp(z, U32.to_nat(1))), U32.to_nat(need), G, hG)
  Equal.trans(Bool, U32.is_le(need, 1), Cmp.is_le(Nat.cmp(U32.to_nat(need), U32.to_nat(1))), Bool.not(Nat.is_lt(1n, G)), a1,
    Equal.trans(Bool, Cmp.is_le(Nat.cmp(U32.to_nat(need), U32.to_nat(1))), Cmp.is_le(Nat.cmp(G, 1n)), Bool.not(Nat.is_lt(1n, G)), a2, Arr.V.Le.lt(G, 1n)))

# depth_for(need) <= E and 2^depth_for(need) >= need, for need <= 2^E, E < 32
def DFB.le(+need: U32, +G: Nat, +hG: {U32.to_nat(need) == G : Nat}, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}) -> {Nat.is_lt(E, Words.depth_for(need)) == False{} : Bool}:
  FG.le(31n, 0, 0n, E, need, G, {==}, U32.is_le(need, 1), eok0(need, G, hG), hG, Pk.lt0(E), hGE, hE, hE)

def DFB.ge(+need: U32, +G: Nat, +hG: {U32.to_nat(need) == G : Nat}, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(Words.depth_for(need)), G) == False{} : Bool}:
  FG.ge(31n, 0, 0n, E, need, G, {==}, U32.is_le(need, 1), eok0(need, G, hG), hG, Pk.lt0(E), hGE, hE, hE)

# n / 4 + 3 and the output bound
def q4.le(+N: Nat) -> {Nat.is_lt(N, Pk.q4(N)) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      ge.addl(3n, x, Pk.q4(x), q4.le(x))

def q4.g(+N: Nat) -> {Nat.is_lt(N, Nat.double(Nat.double(Nat.add(Pk.q4(N), 3n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g(x)

# Output side conditions of inflate for an output of N bytes, N + 1024 <= 2^K
def U.lt(+N: Nat, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 1024n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(Nat.add(N, 1024n), Arr.AR.P2(K), Arr.C4.Nat.up(32n, 1n), Arr.BP.lt.succ.flip(Nat.add(N, 1024n), Arr.AR.P2(K), hN), Sk.p2.up(K, 32n, Rd.lt.addr(2n, K, 32n, hK)))

# N + X < 2^32 for X <= 1024
def U.ltx(+N: Nat, +X: Nat, +hX: {Nat.is_lt(1024n, X) == False{} : Bool}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, X), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(Nat.add(N, X), Nat.add(N, 1024n), Arr.C4.Nat.up(32n, 1n), ge.add2(N, 1024n, N, X, Pk.lt.irrefl(N), hX), U.lt(N, K, hK, hN))

def need.v(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 3 : U32)) == Nat.add(Pk.q4(N), 3n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T3 = U32.to_nat(3)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = ge.add2(N, 1024n, Pk.q4(N), T3, q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), T3), Nat.add(N, 1024n), U, h1, U.lt(N, K, hK, hN))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), T3), U), Nat.is_lt(Nat.add(Pk.q4(N), T3), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T3), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 3)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), T3), Nat.add(Pk.q4(N), 3n), Arr.BP.U.add(U32.shrn(n, 2n), 3, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 3n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def need.le(+N: Nat, +K: Nat, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 3n)) == False{} : Bool}:
  ge.trans(Arr.AR.P2(K), Nat.add(N, 1024n), Nat.add(Pk.q4(N), 3n), Arr.BP.lt.succ.flip(Nat.add(N, 1024n), Arr.AR.P2(K), hN), ge.add2(N, 1024n, Pk.q4(N), 3n, q4.le(N), {==}))

def OUT.le(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 3 : U32))) == False{} : Bool}:
  DFB.le(((n >> 2n) + 3 : U32), Nat.add(Pk.q4(N), 3n), need.v(n, N, hn, K, hK, hN), K, Rd.lt.addr(2n, K, 32n, hK), need.le(N, K, hN))

def OUT.e(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 3 : U32)), K, 32n, OUT.le(n, N, hn, K, hK, hN), Rd.lt.addr(2n, K, 32n, hK))

def OUT.e2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 3 : U32)), 2n+K, 32n, OUT.le(n, N, hn, K, hK, hN), hK)

def OUT.O(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(N, Lk.Bd(Words.depth_for(((n >> 2n) + 3 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 3 : U32)
  +G = Nat.add(Pk.q4(N), 3n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = DFB.ge(need, G, need.v(n, N, hn, K, hK, hN), K, Rd.lt.addr(2n, K, 32n, hK), need.le(N, K, hN))
  +g2 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))), Nat.is_lt(Nat.double(P), Nat.double(G)), False{}, Arr.BP.dbl.lt(Nat.double(P), Nat.double(G)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(P), Nat.double(G)), Nat.is_lt(P, G), False{}, Arr.BP.dbl.lt(P, G), g))
  Rd.lt.le(Nat.double(Nat.double(G)), N, Nat.double(Nat.double(P)), q4.g(N), Rd.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), g2))

def OUT.c(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(N, U32.to_nat((n + 1024 : U32))) == True{} : Bool}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T = U32.to_nat(1024)
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), T), U), Nat.is_lt(Nat.add(N, T), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T), U), U32.to_nat(n), N, hn), U.ltx(N, T, {==}, K, hK, hN))
  +e = Equal.trans(Nat, U32.to_nat(U32.add(n, 1024)), Nat.add(U32.to_nat(n), T), Nat.add(N, T), Arr.BP.U.add(n, 1024, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, T), U32.to_nat(n), N, hn))
  Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(U32.add(n, 1024))), Nat.is_lt(N, Nat.add(N, T)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(U32.add(n, 1024)), Nat.add(N, T), e), lt.addk(N, 1023n))

# The input as the reader's segment
# ---------------------------------

def sg.split(m: Nat, +k: Nat, +rs: List<&2, U32>, +Q: Nat) -> {S.bbits(Rd.seg(Nat.add(m, k), rs, Q)) == S.app(S.bbits(Rd.seg(m, rs, Q)), S.bbits(Rd.seg(k, rs, Nat.add(m, Q)))) : List<&2, Bool>}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +X = S.bitsn(8n, Pk.Sp(rs, Q))
      +Y = S.bbits(Rd.seg(p, rs, 1n+Q))
      +Z1 = S.bbits(Rd.seg(k, rs, Nat.add(p, 1n+Q)))
      +Z = S.bbits(Rd.seg(k, rs, 1n+Nat.add(p, Q)))
      Equal.trans(List<&2, Bool>, S.app(X, S.bbits(Rd.seg(Nat.add(p, k), rs, 1n+Q))), S.app(X, S.app(Y, Z1)), S.app(S.app(X, Y), Z),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(X, l), S.bbits(Rd.seg(Nat.add(p, k), rs, 1n+Q)), S.app(Y, Z1), sg.split(p, k, rs, 1n+Q)),
        Equal.trans(List<&2, Bool>, S.app(X, S.app(Y, Z1)), S.app(X, S.app(Y, Z)), S.app(S.app(X, Y), Z),
          Equal.cong(Nat, List<&2, Bool>, j => S.app(X, S.app(Y, S.bbits(Rd.seg(k, rs, j)))), Nat.add(p, 1n+Q), 1n+Nat.add(p, Q), Arr.C4.Nat.add_succ(p, Q)),
          Equal.sym(List<&2, Bool>, S.app(S.app(X, Y), Z), S.app(X, S.app(Y, Z)), RB.app.assoc(X, Y, Z))))

def sgSL(k: Nat, +n: Nat, +rs: List<&2, U32>) -> {Lk.SL(rs, k, Rd.seg(n, rs, k)) == Rd.seg(Nat.add(k, n), rs, 0n) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, Lk.SL(rs, p, Rd.seg(1n+n, rs, p)), Rd.seg(Nat.add(p, 1n+n), rs, 0n), Rd.seg(1n+Nat.add(p, n), rs, 0n), sgSL(p, 1n+n, rs),
        Equal.cong(Nat, List<&2, U32>, z => Rd.seg(z, rs, 0n), Nat.add(p, 1n+n), 1n+Nat.add(p, n), Arr.C4.Nat.add_succ(p, n)))

# bytes 0 .. N - 1 of the packed input are the input's bytes
def seg.bytes(+xs: List<&2, U32>) -> {Rd.seg(Pk.lenn(Lk.rev_onto(xs, [])), Lk.rev_onto(xs, []), 0n) == R.bytes(xs) : List<&2, U32>}:
  +k = Pk.lenn(Lk.rev_onto(xs, []))
  +rs = Lk.rev_onto(xs, [])
  Equal.trans(List<&2, U32>, Rd.seg(k, rs, 0n), Lk.SL(rs, k, []), R.bytes(xs),
    Equal.trans(List<&2, U32>, Rd.seg(k, rs, 0n), Rd.seg(Nat.add(k, 0n), rs, 0n), Lk.SL(rs, k, []), Equal.cong(Nat, List<&2, U32>, z => Rd.seg(z, rs, 0n), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k))), Equal.sym(List<&2, U32>, Lk.SL(rs, k, []), Rd.seg(Nat.add(k, 0n), rs, 0n), sgSL(k, 0n, rs))),
    Equal.trans(List<&2, U32>, Lk.SL(rs, k, []), Lk.RM(rs, []), R.bytes(xs), Lk.SR(rs, []),
      Equal.trans(List<&2, U32>, Lk.RM(rs, []), Lk.bytes_onto(xs, []), R.bytes(xs), Lk.RO(xs, [], []), Lk.bo(xs))))

# a byte's bits do not see the bits above it
def b8bits(+x: U32) -> {S.bitsn(8n, U32.and(x, 255)) == S.bitsn(8n, x) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(8n, U32.and(x, 255)), RB.zand(S.bitsn(8n, x), RB.ones(S.blen(S.bitsn(8n, x)))), S.bitsn(8n, x), RB.bits.and(8n, x, 255), RB.zand.ones1(S.bitsn(8n, x)))

def bb.bytes(+xs: List<&2, U32>) -> {S.bbits(R.bytes(xs)) == S.bbits(xs) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, U32.and(x, 255)), S.bbits(R.bytes(t))), S.app(S.bitsn(8n, x), S.bbits(R.bytes(t))), S.app(S.bitsn(8n, x), S.bbits(t)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bbits(R.bytes(t))), S.bitsn(8n, U32.and(x, 255)), S.bitsn(8n, x), b8bits(x)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bitsn(8n, x), l), S.bbits(R.bytes(t)), S.bbits(t), bb.bytes(t)))

def ro.len(+xs: List<&2, U32>, +acc: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(xs, acc)) == Nat.add(Pk.lenn(xs), Pk.lenn(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{x, acc})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(acc)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(acc)), ro.len(t, Con{x, acc}), Arr.C4.Nat.add_succ(Pk.lenn(t), Pk.lenn(acc)))

def ro.len0(+xs: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(xs, [])) == Pk.lenn(xs) : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(xs), 0n), Pk.lenn(xs), ro.len(xs, []), Arr.C4.Nat.add_zero(Pk.lenn(xs)))
