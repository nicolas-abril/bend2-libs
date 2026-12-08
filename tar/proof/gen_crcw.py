# writes crcw.bend: python3 gen_crcw.py crcw.bend
import sys
out = sys.argv[1]

B = [f'b{i}' for i in range(11)]
T, F = 'True{}', 'False{}'


def wc(bits, tail):
    s = tail
    for b in reversed(bits):
        s = f'WCon{{{b}, {s}}}'
    return s


def X(m, bits=None):
    bits = B[:m] if bits is None else bits
    return f'U32{{{wc(bits, f"Word.zero({32 - len(bits)}n)")}}}'


def N(m):
    return '0' if m < 0 else str(2 ** m)


def ps(bits):
    return ', '.join(f'+{b}: Bool' for b in bits)


def args(bits):
    return ', '.join(bits)


X8 = X(8)
o = []
w = o.append

w('''# Crc.TT()'s entries by walking the tree on the index's bits: D.bt.get
# on any tree of 2048 leaves at an 11-bit index is W11 (the walk, no
# arithmetic); the eight tables are subtrees, and each one's leaves are
# eight steps of the one before (rel, checked once per table).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../crc32/crc32.bend as Crc32
import ./crc.bend as Crc

# The walk
# --------
# W_m follows bits m-1 .. 0 (False is left); W0 takes the rightmost leaf.
def W0(t: Arr.D.BT) -> U32:
  match t:
    case Arr.BTL{+x}:
      x
    case Arr.BTN{+l, +r}:
      W0(r)
''')
for m in range(1, 12):
    bb = B[:m]
    pv = args(B[:m - 1])
    pre = (pv + ', ') if pv else ''
    w(f'''def W{m}(t: Arr.D.BT, {', '.join(f'{b}: Bool' for b in bb)}) -> U32:
  match t:
    case Arr.BTL{{+x}}:
      x
    case Arr.BTN{{+l, +r}}:
      match {bb[-1]}:
        case False{{}}:
          W{m - 1}({('l, ' + pv) if pv else 'l'})
        case True{{}}:
          W{m - 1}({('r, ' + pv) if pv else 'r'})
''')

# step lemmas on one bit
w('''# One bit of arithmetic
# ---------------------
# a bit under a zero bit adds through, carry False
def ADB(p: Nat, +b: Bool, +at: Word(p), +bt: Word(p)) -> {Word.adc(1n+p, WCon{False{}, at}, WCon{b, bt}, False{}, False{}) == WCon{b, Word.adc(p, at, bt, False{}, False{})} : Word(1n+p)}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# a bit minus a zero bit, borrow none (carry True)
def ADS(p: Nat, +a: Bool, +at: Word(p), +bt: Word(p)) -> {Word.adc(1n+p, WCon{a, at}, WCon{False{}, bt}, True{}, True{}) == WCon{a, Word.adc(p, at, bt, True{}, True{})} : Word(1n+p)}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

# a bit and a one bit
def AND1(p: Nat, +a: Bool, +at: Word(p), +bt: Word(p)) -> {Word.and(1n+p, WCon{a, at}, WCon{True{}, bt}) == WCon{a, Word.and(p, at, bt)} : Word(1n+p)}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

# a comparison that is not LT stays not LT under a bit against zero
def CF(c: Cmp, +a: Bool, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(a, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      Arr.C1.Bool.clash.ft({Cmp.is_lt(Word.cmp.fin(a, False{}, LT{})) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case EQ{}:
      match a:
        case False{}:
          {==}
        case True{}:
          {==}
    case GT{}:
      {==}

# no word is below zero
def NLTG(p: Nat, v: Word(p)) -> {Cmp.is_lt(Word.cmp(p, v, Word.zero(p))) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      match v:
        case WCon{a, t}:
          CF(Word.cmp(q, t, Word.zero(q)), a, NLTG(q, t))
''')


def chain(k, Fform, A, Atail, Bv, Btail, r, step, rhs):
    """{Fform(32n, A.., B..) == rhs : Word(32n)}, one step lemma per bit"""
    def Tj(j):
        Aj = wc(A[j:k], Atail)
        Bj = wc(Bv[j:k], Btail)
        return wc(r[:j], Fform(f'{32 - j}n', Aj, Bj))
    def go(j):
        if j == k:
            return '{==}'
        Aj1 = wc(A[j + 1:k], Atail)
        Bj1 = wc(Bv[j + 1:k], Btail)
        Aj = wc(A[j:k], Atail)
        Bj = wc(Bv[j:k], Btail)
        st = (f'Equal.cong(Word({32 - j}n), Word(32n), z => {wc(r[:j], "z")}, '
              f'{Fform(f"{32 - j}n", Aj, Bj)}, WCon{{{r[j]}, {Fform(f"{31 - j}n", Aj1, Bj1)}}}, '
              f'{step(f"{31 - j}n", j, Aj1, Bj1)})')
        return f'Equal.trans(Word(32n), {Tj(j)}, {Tj(j + 1)}, {rhs}, {st},\n    {go(j + 1)})'
    return go(0)


adc_ff = lambda n, a, b: f'Word.adc({n}, {a}, {b}, False{{}}, False{{}})'
adc_tt = lambda n, a, b: f'Word.adc({n}, {a}, {b}, True{{}}, True{{}})'
wand = lambda n, a, b: f'Word.and({n}, {a}, {b})'

w('''# The index arithmetic on variable bits
# -------------------------------------
''')
# SUBm: X_m with bit m-1 set, minus 2^(m-1), is X_(m-1)
for m in range(2, 12):
    bb = B[:m - 1]
    R = f'WCon{{True{{}}, Word.zero({32 - m}n)}}'
    XT = f'U32{{{wc(bb, R)}}}'
    Cw = wc([F] * (m - 1), R)
    rhs = wc(bb, f'Word.zero({33 - m}n)')
    pr = chain(m - 1, adc_tt, bb, R, [F] * (m - 1), R, bb,
               lambda p, j, a1, b1: f'ADS({p}, {bb[j]}, {a1}, {b1})', rhs)
    w(f'''def SUB{m}({ps(bb)}) -> {{U32.sub({XT}, {N(m - 1)}) == {X(m - 1, bb)} : U32}}:
  Equal.cong(Word(32n), U32, v => U32{{v}}, {adc_tt('32n', wc(bb, R), Cw)}, {rhs},
    {pr})
''')
    w(f'''def NLT{m}({ps(bb)}) -> {{U32.is_lt({XT}, {N(m - 1)}) == False{{}} : Bool}}:
  NLTG({m - 1}n, {wc(bb, 'WNil{}')})
''')

# AND11: X11 and 2047 is X11
b11 = B[:11]
X11w = wc(b11, 'Word.zero(21n)')
Mw = wc([T] * 11, 'Word.zero(21n)')
w(f'''def AND11({ps(b11)}) -> {{U32.and({X(11)}, U32.sub(2048, 1)) == {X(11)} : U32}}:
  Equal.cong(Word(32n), U32, v => U32{{v}}, {wand('32n', X11w, Mw)}, {X11w},
    {chain(11, wand, b11, 'Word.zero(21n)', [T] * 11, 'Word.zero(21n)', b11, lambda p, j, a1, b1: f'AND1({p}, {b11[j]}, {a1}, {b1})', X11w)})
''')

# The levels
w('''# The levels
# ----------
# D.bt.get.go at 2^m leaves and an m-bit index is the walk
def LV0z(t: Arr.D.BT) -> {Arr.D.bt.get.go(t, 0, U32{Word.zero(32n)}, U32.is_lt(U32{Word.zero(32n)}, 0)) == W0(t) : U32}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      LV0z(r)

def LV0(t: Arr.D.BT) -> {Arr.D.bt.get.go(t, 1, U32{Word.zero(32n)}, U32.is_lt(U32{Word.zero(32n)}, 0)) == W0(t) : U32}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      LV0z(r)

def LV1(t: Arr.D.BT, +b0: Bool) -> {Arr.D.bt.get.go(t, 2, U32{WCon{b0, Word.zero(31n)}}, U32.is_lt(U32{WCon{b0, Word.zero(31n)}}, 1)) == W1(t, b0) : U32}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      match b0:
        case False{}:
          LV0(l)
        case True{}:
          LV0(r)
''')
for m in range(2, 12):
    bb = B[:m]
    pb = B[:m - 1]
    Xm = X(m)
    R = f'WCon{{True{{}}, Word.zero({32 - m}n)}}'
    XT = f'U32{{{wc(pb, R)}}}'
    Xp = X(m - 1)
    w(f'''def LV{m}(t: Arr.D.BT, {ps(bb)}) -> {{Arr.D.bt.get.go(t, {N(m)}, {Xm}, U32.is_lt({Xm}, {N(m - 1)})) == W{m}(t, {args(bb)}) : U32}}:
  match t:
    case Arr.BTL{{+x}}:
      {{==}}
    case Arr.BTN{{+l, +r}}:
      match {bb[-1]}:
        case False{{}}:
          LV{m - 1}(l, {args(pb)})
        case True{{}}:
          %Equal.sym(Bool, U32.is_lt({XT}, {N(m - 1)}), False{{}}, NLT{m}({args(pb)})) : {{Arr.D.bt.get.go(Arr.BTN{{l, r}}, {N(m)}, {XT}, _) == W{m}(Arr.BTN{{l, r}}, {args(pb)}, True{{}}) : U32}}
          %Equal.sym(U32, U32.sub({XT}, {N(m - 1)}), {Xp}, SUB{m}({args(pb)})) : {{Arr.D.bt.get.go(r, {N(m - 1)}, _, U32.is_lt(_, {N(m - 2)})) == W{m - 1}(r, {args(pb)}) : U32}}
          LV{m - 1}(r, {args(pb)})
''')

w(f'''# D.bt.get on a tree of 2048 leaves at an 11-bit index is W11
def GET(t: Arr.D.BT, {ps(b11)}, +hs: {{Arr.D.bt.size(t) == 2048 : U32}}) -> {{Arr.D.bt.get(t, {X(11)}) == W11(t, {args(b11)}) : U32}}:
  %Equal.sym(U32, Arr.D.bt.size(t), 2048, hs) : {{Arr.D.bt.get.go(t, _, U32.and({X(11)}, U32.sub(_, 1)), U32.is_lt(U32.and({X(11)}, U32.sub(_, 1)), U32.shr(_))) == W11(t, {args(b11)}) : U32}}
  %Equal.sym(U32, U32.and({X(11)}, U32.sub(2048, 1)), {X(11)}, AND11({args(b11)})) : {{Arr.D.bt.get.go(t, 2048, _, U32.is_lt(_, U32.shr(2048))) == W11(t, {args(b11)}) : U32}}
  LV11(t, {args(b11)})

def SZ() -> {{Arr.D.bt.size(Crc.TT()) == 2048 : U32}}:
  {{==}}

# Subtrees
# --------
# NAV_j takes bits 7+j .. 8; W_m is W8 in the subtree its top bits pick
def NAV1(t: Arr.D.BT, b8: Bool) -> Arr.D.BT:
  match t:
    case Arr.BTL{{+x}}:
      Arr.BTL{{x}}
    case Arr.BTN{{+l, +r}}:
      match b8:
        case False{{}}:
          l
        case True{{}}:
          r
''')
for j in (2, 3):
    hb = B[8:8 + j]
    w(f'''def NAV{j}(t: Arr.D.BT, {', '.join(f'{b}: Bool' for b in hb)}) -> Arr.D.BT:
  match t:
    case Arr.BTL{{+x}}:
      Arr.BTL{{x}}
    case Arr.BTN{{+l, +r}}:
      match {hb[-1]}:
        case False{{}}:
          NAV{j - 1}(l, {args(hb[:-1])})
        case True{{}}:
          NAV{j - 1}(r, {args(hb[:-1])})
''')
for m in (9, 10, 11):
    bb = B[:m]
    hb = B[8:m]
    j = m - 8
    w(f'''def SP{m}(t: Arr.D.BT, {ps(bb)}) -> {{W{m}(t, {args(bb)}) == W8(NAV{j}(t, {args(hb)}), {args(B[:8])}) : U32}}:
  match t:
    case Arr.BTL{{+x}}:
      {{==}}
    case Arr.BTN{{+l, +r}}:
      match {bb[-1]}:
        case False{{}}:
          {'{==}' if m == 9 else f'SP{m - 1}(l, {args(bb[:-1])})'}
        case True{{}}:
          {'{==}' if m == 9 else f'SP{m - 1}(r, {args(bb[:-1])})'}
''')

# relation and leaf equality
w('''# One byte apart
# --------------
# rel(t, u): same shape, each leaf of t eight steps from u's
def beq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case True{} False{}:
      False{}
    case False{} True{}:
      False{}

def weq(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          Bool.and(beq(x, y), weq(p, at, bt))

def WEQ(n: Nat, a: Word(n), b: Word(n), h: {weq(n, a, b) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{True{}, at} WCon{True{}, bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, at, bt, WEQ(p, at, bt, h))
        case WCon{False{}, at} WCon{False{}, bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, at, bt, WEQ(p, at, bt, h))
        case WCon{True{}, at} WCon{False{}, bt}:
          Arr.C1.Bool.clash.ft({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)}, h)
        case WCon{False{}, at} WCon{True{}, bt}:
          Arr.C1.Bool.clash.ft({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)}, h)

def ueq32(a: U32, b: U32) -> Bool:
  match a b:
    case U32{x} U32{y}:
      weq(32n, x, y)

def UEQ32(a: U32, b: U32, h: {ueq32(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, v => U32{v}, x, y, WEQ(32n, x, y, h))

def rel(t: Arr.D.BT, u: Arr.D.BT) -> Bool:
  match t u:
    case Arr.BTL{x} Arr.BTL{y}:
      ueq32(x, Crc32.bits(8n, y))
    case Arr.BTN{l1, r1} Arr.BTN{l2, r2}:
      Bool.and(rel(l1, l2), rel(r1, r2))
    case Arr.BTL{x} Arr.BTN{l2, r2}:
      False{}
    case Arr.BTN{l1, r1} Arr.BTL{y}:
      False{}

def REL0(t: Arr.D.BT, u: Arr.D.BT, h: {rel(t, u) == True{} : Bool}) -> {W0(t) == Crc32.bits(8n, W0(u)) : U32}:
  match t u:
    case Arr.BTL{x} Arr.BTL{y}:
      UEQ32(x, Crc32.bits(8n, y), h)
    case Arr.BTN{l1, r1} Arr.BTN{l2, r2}:
      REL0(r1, r2, Arr.BP.and.r(rel(l1, l2), rel(r1, r2), h))
    case Arr.BTL{x} Arr.BTN{l2, r2}:
      Arr.C1.Bool.clash.ft({W0(Arr.BTL{x}) == Crc32.bits(8n, W0(Arr.BTN{l2, r2})) : U32}, h)
    case Arr.BTN{l1, r1} Arr.BTL{y}:
      Arr.C1.Bool.clash.ft({W0(Arr.BTN{l1, r1}) == Crc32.bits(8n, W0(Arr.BTL{y})) : U32}, h)
''')
for m in range(1, 9):
    bb = B[:m]
    pv = args(B[:m - 1])
    pre = (', ' + pv) if pv else ''
    w(f'''def REL{m}(t: Arr.D.BT, u: Arr.D.BT, {ps(bb)}, h: {{rel(t, u) == True{{}} : Bool}}) -> {{W{m}(t, {args(bb)}) == Crc32.bits(8n, W{m}(u, {args(bb)})) : U32}}:
  match t u:
    case Arr.BTL{{x}} Arr.BTL{{y}}:
      UEQ32(x, Crc32.bits(8n, y), h)
    case Arr.BTN{{l1, r1}} Arr.BTN{{l2, r2}}:
      match {bb[-1]}:
        case False{{}}:
          REL{m - 1}(l1, l2{pre}, Arr.BP.and.l(rel(l1, l2), rel(r1, r2), h))
        case True{{}}:
          REL{m - 1}(r1, r2{pre}, Arr.BP.and.r(rel(l1, l2), rel(r1, r2), h))
    case Arr.BTL{{x}} Arr.BTN{{l2, r2}}:
      Arr.C1.Bool.clash.ft({{W{m}(Arr.BTL{{x}}, {args(bb)}) == Crc32.bits(8n, W{m}(Arr.BTN{{l2, r2}}, {args(bb)})) : U32}}, h)
    case Arr.BTN{{l1, r1}} Arr.BTL{{y}}:
      Arr.C1.Bool.clash.ft({{W{m}(Arr.BTN{{l1, r1}}, {args(bb)}) == Crc32.bits(8n, W{m}(Arr.BTL{{y}}, {args(bb)})) : U32}}, h)
''')

# index tree
w('''# The index tree: IT8's leaf at i is i
def IT0(''' + ps(B[:8]) + f''') -> Arr.D.BT:
  Arr.BTL{{{X8}}}
''')
for m in range(1, 9):
    hb = B[m:8]
    sig = ps(hb)
    rest = (', ' + args(hb)) if hb else ''
    w(f'''def IT{m}({sig}) -> Arr.D.BT:
  Arr.BTN{{IT{m - 1}(False{{}}{rest}), IT{m - 1}(True{{}}{rest})}}
''')
w(f'''def ITW0({ps(B[:8])}) -> {{W0(IT0({args(B[:8])})) == {X8} : U32}}:
  {{==}}
''')
for m in range(1, 9):
    lo = B[:m]
    hb = B[m:8]
    rest = (', ' + args(hb)) if hb else ''
    pl = args(B[:m - 1])
    pl_ = (pl + ', ') if pl else ''
    w(f'''def ITW{m}({ps(B[:8])}) -> {{W{m}(IT{m}({args(hb)}), {args(lo)}) == {X8} : U32}}:
  match {lo[-1]}:
    case False{{}}:
      ITW{m - 1}({pl_}False{{}}{rest})
    case True{{}}:
      ITW{m - 1}({pl_}True{{}}{rest})
''')

# the tables
b8 = B[:8]
a8 = args(b8)


def kb(k):
    return [T if (k >> i) & 1 else F for i in range(3)]


def S(k):
    return f'NAV3(Crc.TT(), {", ".join(kb(k))})'


def W8S(k):
    return f'W8({S(k)}, {a8})'


IDX = {0: f'U32.add(0, {X8})', 1: f'U32.add(U32.add(0, 256), {X8})', 2: f'U32.add(U32.add(0, 512), {X8})',
       3: f'U32.add(U32.add(0, 768), {X8})', 4: f'U32.add(1024, {X8})', 5: f'U32.add(U32.add(1024, 256), {X8})',
       6: f'U32.add(U32.add(1024, 512), {X8})', 7: f'U32.add(U32.add(1024, 768), {X8})'}


def X11k(k):
    return X(11, b8 + kb(k))


w('''# The eight tables
# ----------------
# table k's entries at 256k + i are the subtree NAV3(TT, k)'s walk
''')
for k in range(8):
    kw = wc(b8, wc(kb(k), 'Word.zero(21n)'))
    Ck = wc([F] * 8, wc(kb(k), 'Word.zero(21n)'))
    X8w = wc(b8, 'Word.zero(24n)')
    pr = chain(8, adc_ff, [F] * 8, wc(kb(k), 'Word.zero(21n)'), b8, 'Word.zero(24n)', b8,
               lambda p, j, a1, b1: f'ADB({p}, {b8[j]}, {a1}, {b1})', kw)
    w(f'''def ADD{k}({ps(b8)}) -> {{{IDX[k]} == {X11k(k)} : U32}}:
  Equal.cong(Word(32n), U32, v => U32{{v}}, {adc_ff('32n', Ck, X8w)}, {kw},
    {pr})
''')


def gk(name, idx, eq, k):
    return f'''def {name}({ps(b8)}) -> {{Arr.D.bt.get(Crc.TT(), {idx}) == {W8S(k)} : U32}}:
  Equal.trans(U32, Arr.D.bt.get(Crc.TT(), {idx}), Arr.D.bt.get(Crc.TT(), {X11k(k)}), {W8S(k)},
    Equal.cong(U32, U32, z => Arr.D.bt.get(Crc.TT(), z), {idx}, {X11k(k)}, {eq}),
    Equal.trans(U32, Arr.D.bt.get(Crc.TT(), {X11k(k)}), W11(Crc.TT(), {a8}, {", ".join(kb(k))}), {W8S(k)},
      GET(Crc.TT(), {a8}, {", ".join(kb(k))}, SZ()),
      SP11(Crc.TT(), {a8}, {", ".join(kb(k))})))
'''


for k in range(8):
    w(gk(f'GK{k}', IDX[k], f'ADD{k}({a8})', k))
w(gk('GKL', X8, '{==}', 0))

for k in range(1, 8):
    w(f'''def RK{k}() -> {{rel({S(k)}, {S(k - 1)}) == True{{}} : Bool}}:
  {{==}}
''')
w(f'''def RI() -> {{rel({S(0)}, IT8()) == True{{}} : Bool}}:
  {{==}}
''')

for k in range(1, 8):
    gp = f'Arr.D.bt.get(Crc.TT(), {IDX[k - 1]})'
    w(f'''# table {k} is table {k - 1} one byte on
def EK{k}({ps(b8)}) -> {{Arr.D.bt.get(Crc.TT(), {IDX[k]}) == Crc32.bits(8n, {gp}) : U32}}:
  Equal.trans(U32, Arr.D.bt.get(Crc.TT(), {IDX[k]}), {W8S(k)}, Crc32.bits(8n, {gp}), GK{k}({a8}),
    Equal.trans(U32, {W8S(k)}, Crc32.bits(8n, {W8S(k - 1)}), Crc32.bits(8n, {gp}),
      REL8({S(k)}, {S(k - 1)}, {a8}, RK{k}()),
      Equal.cong(U32, U32, z => Crc32.bits(8n, z), {W8S(k - 1)}, {gp}, Equal.sym(U32, {gp}, {W8S(k - 1)}, GK{k - 1}({a8})))))
''')


def t0(name, idx, gkn):
    return f'''def {name}({ps(b8)}) -> {{Arr.D.bt.get(Crc.TT(), {idx}) == Crc32.bits(8n, {X8}) : U32}}:
  Equal.trans(U32, Arr.D.bt.get(Crc.TT(), {idx}), {W8S(0)}, Crc32.bits(8n, {X8}), {gkn}({a8}),
    Equal.trans(U32, {W8S(0)}, Crc32.bits(8n, W8(IT8(), {a8})), Crc32.bits(8n, {X8}),
      REL8({S(0)}, IT8(), {a8}, RI()),
      Equal.cong(U32, U32, z => Crc32.bits(8n, z), W8(IT8(), {a8}), {X8}, ITW8({a8}))))
'''


w('# table 0 holds eight steps of its index')
w(t0('TZ', IDX[0], 'GK0'))
w(t0('TL', X8, 'GKL'))
open(out, 'w').write('\n'.join(o))

# pattern variables are reused: mark them all (+)
import re
txt = open(out).read()
lines = []
for l in txt.split('\n'):
    if l.lstrip().startswith('case '):
        l = re.sub(r'([{,] ?)([a-z][A-Za-z0-9_]*)(?=[,}])', lambda m: m.group(1) + '+' + m.group(2), l)
    lines.append(l)
open(out, 'w').write('\n'.join(lines))
txt = open(out).read()
txt = re.sub(r'case 1n\+([a-z])\b:', r'case 1n+(+\1):', txt)
open(out, 'w').write(txt)
