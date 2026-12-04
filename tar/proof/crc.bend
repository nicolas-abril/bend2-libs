# C: Crc32.fast keeps the array it reads. fast only reads `a` (Array.get)
# and the table it builds (tab0, tabk: Array.set over Array.new), so with
# a = toArr(t) both are mirror trees: the table is toArr(tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256)) (TBL is
# table's own construction on trees, gget.bend's bset) and every read is
# D.bt.get. CV is fast's value, computed on the trees.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../crc32/crc32.bend as Crc32
import ./gget.bend as G

# The table
# ---------

def tab0m(n: Nat, +t: Arr.D.BT, +i: U32) -> Arr.D.BT:
  match n:
    case 0n:
      t
    case 1n+p:
      tab0m(p, G.bset(t, i, Crc32.bits(8n, i)), (i + 1 : U32))

def tab0.ok(n: Nat, +t: Arr.D.BT, +i: U32) -> {Crc32.tab0(n, Arr.AR.toArr(t), i) == Arr.AR.toArr(tab0m(n, t, i)) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +t2 = G.bset(t, i, Crc32.bits(8n, i))
      Equal.trans(Array<U32>, Crc32.tab0(p, Array.set(U32, Arr.AR.toArr(t), i, Crc32.bits(8n, i)), (i + 1 : U32)), Crc32.tab0(p, Arr.AR.toArr(t2), (i + 1 : U32)), Arr.AR.toArr(tab0m(p, t2, (i + 1 : U32))),
        Equal.cong(Array<U32>, Array<U32>, x => Crc32.tab0(p, x, (i + 1 : U32)), Array.set(U32, Arr.AR.toArr(t), i, Crc32.bits(8n, i)), Arr.AR.toArr(t2), G.gset(t, i, Crc32.bits(8n, i))),
        tab0.ok(p, t2, (i + 1 : U32)))

def tabkm(n: Nat, +t: Arr.D.BT, +i: U32) -> Arr.D.BT:
  match n:
    case 0n:
      t
    case 1n+p:
      +pv = Arr.D.bt.get(t, (i - 256 : U32))
      +v = Arr.D.bt.get(t, (pv .&. 255 : U32))
      tabkm(p, G.bset(t, i, ((pv >> 8n) .^. v : U32)), (i + 1 : U32))

def tabk.ok(n: Nat, +t: Arr.D.BT, +i: U32) -> {Crc32.tabk(n, Arr.AR.toArr(t), i) == Arr.AR.toArr(tabkm(n, t, i)) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +pv = Arr.D.bt.get(t, (i - 256 : U32))
      +v = Arr.D.bt.get(t, (pv .&. 255 : U32))
      +nv = ((pv >> 8n) .^. v : U32)
      +t2 = G.bset(t, i, nv)
      +i1 = (i + 1 : U32)
      Equal.trans(Array<U32>, Crc32.tabk(p, Crc32.tabk_at(Array.get(U32, Arr.AR.toArr(t), (i - 256 : U32)), i), i1), Crc32.tabk(p, Crc32.tabk_got(Array.get(U32, Arr.AR.toArr(t), (pv .&. 255 : U32)), pv, i), i1), Arr.AR.toArr(tabkm(p, t2, i1)),
        Equal.cong(Array<U32> & U32, Array<U32>, r => Crc32.tabk(p, Crc32.tabk_at(r, i), i1), Array.get(U32, Arr.AR.toArr(t), (i - 256 : U32)), (Arr.AR.toArr(t), pv), G.gget(t, (i - 256 : U32))),
        Equal.trans(Array<U32>, Crc32.tabk(p, Crc32.tabk_got(Array.get(U32, Arr.AR.toArr(t), (pv .&. 255 : U32)), pv, i), i1), Crc32.tabk(p, Array.set(U32, Arr.AR.toArr(t), i, nv), i1), Arr.AR.toArr(tabkm(p, t2, i1)),
          Equal.cong(Array<U32> & U32, Array<U32>, r => Crc32.tabk(p, Crc32.tabk_got(r, pv, i), i1), Array.get(U32, Arr.AR.toArr(t), (pv .&. 255 : U32)), (Arr.AR.toArr(t), v), G.gget(t, (pv .&. 255 : U32))),
          Equal.trans(Array<U32>, Crc32.tabk(p, Array.set(U32, Arr.AR.toArr(t), i, nv), i1), Crc32.tabk(p, Arr.AR.toArr(t2), i1), Arr.AR.toArr(tabkm(p, t2, i1)),
            Equal.cong(Array<U32>, Array<U32>, x => Crc32.tabk(p, x, i1), Array.set(U32, Arr.AR.toArr(t), i, nv), Arr.AR.toArr(t2), G.gset(t, i, nv)),
            tabk.ok(p, t2, i1))))

# the table as a tree is TT = tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256),
# written out (a def for it would be compared against its body, which
# evaluates the whole table)
def tbl.a() -> {Crc32.table() == Crc32.tabk(768n, Crc32.tab0(256n, Array.new(U32, 10n, 0), 0), 256) : Array<U32>}:
  {==}

def tbl.b() -> {Crc32.tabk(768n, Crc32.tab0(256n, Array.new(U32, 10n, 0), 0), 256) == Arr.AR.toArr(tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256)) : Array<U32>}:
  +t0 = tab0m(256n, Pk.Zt(10n), 0)
  Equal.trans(Array<U32>, Crc32.tabk(768n, Crc32.tab0(256n, Array.new(U32, 10n, 0), 0), 256), Crc32.tabk(768n, Arr.AR.toArr(t0), 256), Arr.AR.toArr(tabkm(768n, t0, 256)),
    Equal.trans(Array<U32>, Crc32.tabk(768n, Crc32.tab0(256n, Array.new(U32, 10n, 0), 0), 256), Crc32.tabk(768n, Crc32.tab0(256n, Arr.AR.toArr(Pk.Zt(10n)), 0), 256), Crc32.tabk(768n, Arr.AR.toArr(t0), 256),
      Equal.cong(Array<U32>, Array<U32>, x => Crc32.tabk(768n, Crc32.tab0(256n, x, 0), 256), Array.new(U32, 10n, 0), Arr.AR.toArr(Pk.Zt(10n)), Pk.Zt.new(10n)),
      Equal.cong(Array<U32>, Array<U32>, x => Crc32.tabk(768n, x, 256), Crc32.tab0(256n, Arr.AR.toArr(Pk.Zt(10n)), 0), Arr.AR.toArr(t0), tab0.ok(256n, Pk.Zt(10n), 0))),
    tabk.ok(768n, t0, 256))

def table.ok() -> {Crc32.table() == Arr.AR.toArr(tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256)) : Array<U32>}:
  Equal.trans(Array<U32>, Crc32.table(), Crc32.tabk(768n, Crc32.tab0(256n, Array.new(U32, 10n, 0), 0), 256), Arr.AR.toArr(tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256)), tbl.a(), tbl.b())

# Byte steps
# ----------

def m_byte(+w: U32, +T: Arr.D.BT, +c: U32, +sh: U32) -> U32:
  ((c >> 8n) .^. Arr.D.bt.get(T, ((c .^. U32.shrn(w, U32.to_nat(sh))) .&. 255 : U32)) : U32)

def m_bytes(n: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +j: U32) -> U32:
  match n:
    case 0n:
      c
    case 1n+p:
      m_bytes(p, a, T, m_byte(Arr.D.bt.get(a, (j >> 2n : U32)), T, c, ((j .&. 3) << 3n : U32)), (j + 1 : U32))

def L.bytes(n: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +j: U32) -> {Crc32.ft_bytes(n, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, j) == Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_bytes(n, a, T, c, j)} : Crc32.Ft}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +Q = (j >> 2n : U32)
      +S = ((j .&. 3) << 3n : U32)
      +g = Arr.D.bt.get(a, Q)
      +I = ((c .^. U32.shrn(g, U32.to_nat(S))) .&. 255 : U32)
      +v = Arr.D.bt.get(T, I)
      +c2 = ((c >> 8n) .^. v : U32)
      +j1 = (j + 1 : U32)
      Equal.trans(Crc32.Ft, Crc32.ft_bytes(p, Crc32.ft_byte(Array.get(U32, Arr.AR.toArr(a), Q), Arr.AR.toArr(T), c, S), j1), Crc32.ft_bytes(p, Crc32.ft_byte_got(Array.get(U32, Arr.AR.toArr(T), I), Arr.AR.toArr(a), c), j1), Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_bytes(p, a, T, c2, j1)},
        Equal.cong(Array<U32> & U32, Crc32.Ft, r => Crc32.ft_bytes(p, Crc32.ft_byte(r, Arr.AR.toArr(T), c, S), j1), Array.get(U32, Arr.AR.toArr(a), Q), (Arr.AR.toArr(a), g), G.gget(a, Q)),
        Equal.trans(Crc32.Ft, Crc32.ft_bytes(p, Crc32.ft_byte_got(Array.get(U32, Arr.AR.toArr(T), I), Arr.AR.toArr(a), c), j1), Crc32.ft_bytes(p, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c2}, j1), Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_bytes(p, a, T, c2, j1)},
          Equal.cong(Array<U32> & U32, Crc32.Ft, r => Crc32.ft_bytes(p, Crc32.ft_byte_got(r, Arr.AR.toArr(a), c), j1), Array.get(U32, Arr.AR.toArr(T), I), (Arr.AR.toArr(T), v), G.gget(T, I)),
          L.bytes(p, a, T, c2, j1)))

# Word steps
# ----------

def m_slice4(+T: Arr.D.BT, +x: U32) -> U32:
  +v3 = Arr.D.bt.get(T, (768 + (x .&. 255) : U32))
  +v2 = Arr.D.bt.get(T, (512 + ((x >> 8n) .&. 255) : U32))
  +v1 = Arr.D.bt.get(T, (256 + ((x >> 16n) .&. 255) : U32))
  +v0 = Arr.D.bt.get(T, (x >> 24n : U32))
  (((v3 .^. v2) .^. v1) .^. v0 : U32)

def S4(+T: Arr.D.BT, +x: U32) -> {Crc32.slice4(Arr.AR.toArr(T), x) == (Arr.AR.toArr(T), m_slice4(T, x)) : Array<U32> & U32}:
  +i3 = (768 + (x .&. 255) : U32)
  +i2 = (512 + ((x >> 8n) .&. 255) : U32)
  +i1 = (256 + ((x >> 16n) .&. 255) : U32)
  +i0 = (x >> 24n : U32)
  +v3 = Arr.D.bt.get(T, i3)
  +v2 = Arr.D.bt.get(T, i2)
  +v1 = Arr.D.bt.get(T, i1)
  +v0 = Arr.D.bt.get(T, i0)
  Equal.trans(Array<U32> & U32, Crc32.sl3(Array.get(U32, Arr.AR.toArr(T), i3), x), Crc32.sl2(Array.get(U32, Arr.AR.toArr(T), i2), v3, x), (Arr.AR.toArr(T), m_slice4(T, x)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Crc32.sl3(r, x), Array.get(U32, Arr.AR.toArr(T), i3), (Arr.AR.toArr(T), v3), G.gget(T, i3)),
    Equal.trans(Array<U32> & U32, Crc32.sl2(Array.get(U32, Arr.AR.toArr(T), i2), v3, x), Crc32.sl1(Array.get(U32, Arr.AR.toArr(T), i1), (v3 .^. v2 : U32), x), (Arr.AR.toArr(T), m_slice4(T, x)),
      Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Crc32.sl2(r, v3, x), Array.get(U32, Arr.AR.toArr(T), i2), (Arr.AR.toArr(T), v2), G.gget(T, i2)),
      Equal.trans(Array<U32> & U32, Crc32.sl1(Array.get(U32, Arr.AR.toArr(T), i1), (v3 .^. v2 : U32), x), Crc32.sl0(Array.get(U32, Arr.AR.toArr(T), i0), ((v3 .^. v2) .^. v1 : U32)), (Arr.AR.toArr(T), m_slice4(T, x)),
        Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Crc32.sl1(r, (v3 .^. v2 : U32), x), Array.get(U32, Arr.AR.toArr(T), i1), (Arr.AR.toArr(T), v1), G.gget(T, i1)),
        Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Crc32.sl0(r, ((v3 .^. v2) .^. v1 : U32)), Array.get(U32, Arr.AR.toArr(T), i0), (Arr.AR.toArr(T), v0), G.gget(T, i0)))))

def m_words(n: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +q: U32) -> U32:
  match n:
    case 0n:
      c
    case 1n+p:
      m_words(p, a, T, m_slice4(T, (c .^. Arr.D.bt.get(a, q) : U32)), (q + 1 : U32))

def L.words(n: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +q: U32) -> {Crc32.ft_words(n, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, q) == Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_words(n, a, T, c, q)} : Crc32.Ft}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +g = Arr.D.bt.get(a, q)
      +x = (c .^. g : U32)
      +c2 = m_slice4(T, x)
      +q1 = (q + 1 : U32)
      Equal.trans(Crc32.Ft, Crc32.ft_words(p, Crc32.ft_word(Array.get(U32, Arr.AR.toArr(a), q), Arr.AR.toArr(T), c), q1), Crc32.ft_words(p, Crc32.ft_word_got(Crc32.slice4(Arr.AR.toArr(T), x), Arr.AR.toArr(a)), q1), Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_words(p, a, T, c2, q1)},
        Equal.cong(Array<U32> & U32, Crc32.Ft, r => Crc32.ft_words(p, Crc32.ft_word(r, Arr.AR.toArr(T), c), q1), Array.get(U32, Arr.AR.toArr(a), q), (Arr.AR.toArr(a), g), G.gget(a, q)),
        Equal.trans(Crc32.Ft, Crc32.ft_words(p, Crc32.ft_word_got(Crc32.slice4(Arr.AR.toArr(T), x), Arr.AR.toArr(a)), q1), Crc32.ft_words(p, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c2}, q1), Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_words(p, a, T, c2, q1)},
          Equal.cong(Array<U32> & U32, Crc32.Ft, r => Crc32.ft_words(p, Crc32.ft_word_got(r, Arr.AR.toArr(a)), q1), Crc32.slice4(Arr.AR.toArr(T), x), (Arr.AR.toArr(T), c2), S4(T, x)),
          L.words(p, a, T, c2, q1)))

# Four streams
# ------------

def m_one(+a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +q: U32) -> U32:
  m_slice4(T, (c .^. Arr.D.bt.get(a, q) : U32))

def L.one(+a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +q: U32) -> {Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c, q) == Crc32.Ac{Arr.AR.toArr(a), Arr.AR.toArr(T), m_one(a, T, c, q)} : Crc32.Ac}:
  +g = Arr.D.bt.get(a, q)
  +x = (c .^. g : U32)
  Equal.trans(Crc32.Ac, Crc32.one_w(Array.get(U32, Arr.AR.toArr(a), q), Arr.AR.toArr(T), c), Crc32.one_got(Crc32.slice4(Arr.AR.toArr(T), x), Arr.AR.toArr(a)), Crc32.Ac{Arr.AR.toArr(a), Arr.AR.toArr(T), m_one(a, T, c, q)},
    Equal.cong(Array<U32> & U32, Crc32.Ac, r => Crc32.one_w(r, Arr.AR.toArr(T), c), Array.get(U32, Arr.AR.toArr(a), q), (Arr.AR.toArr(a), g), G.gget(a, q)),
    Equal.cong(Array<U32> & U32, Crc32.Ac, r => Crc32.one_got(r, Arr.AR.toArr(a)), Crc32.slice4(Arr.AR.toArr(T), x), (Arr.AR.toArr(T), m_slice4(T, x)), S4(T, x)))

type M4 is Data:
  M4{c0: U32, c1: U32, c2: U32, c3: U32}

def w4(+a: Arr.D.BT, +T: Arr.D.BT, m: M4) -> Crc32.F4:
  match m:
    case M4{c0, c1, c2, c3}:
      Crc32.F4{Arr.AR.toArr(a), Arr.AR.toArr(T), c0, c1, c2, c3}

# one round of the four streams
def m_round(+a: Arr.D.BT, +T: Arr.D.BT, m: M4, +q: U32, +l: U32) -> M4:
  match m:
    case M4{c0, c1, c2, c3}:
      M4{m_one(a, T, c0, q), m_one(a, T, c1, (q + l : U32)), m_one(a, T, c2, (q + l * 2 : U32)), m_one(a, T, c3, (q + l * 3 : U32))}

def L.round(+a: Arr.D.BT, +T: Arr.D.BT, +c0: U32, +c1: U32, +c2: U32, +c3: U32, +q: U32, +l: U32) -> {Crc32.f4_k0(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c0, q), c1, c2, c3, q, l) == w4(a, T, m_round(a, T, M4{c0, c1, c2, c3}, q, l)) : Crc32.F4}:
  +n0 = m_one(a, T, c0, q)
  +n1 = m_one(a, T, c1, (q + l : U32))
  +n2 = m_one(a, T, c2, (q + l * 2 : U32))
  +n3 = m_one(a, T, c3, (q + l * 3 : U32))
  Equal.trans(Crc32.F4, Crc32.f4_k0(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c0, q), c1, c2, c3, q, l), Crc32.f4_k1(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c1, (q + l : U32)), n0, c2, c3, q, l), w4(a, T, M4{n0, n1, n2, n3}),
    Equal.cong(Crc32.Ac, Crc32.F4, s => Crc32.f4_k0(s, c1, c2, c3, q, l), Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c0, q), Crc32.Ac{Arr.AR.toArr(a), Arr.AR.toArr(T), n0}, L.one(a, T, c0, q)),
    Equal.trans(Crc32.F4, Crc32.f4_k1(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c1, (q + l : U32)), n0, c2, c3, q, l), Crc32.f4_k2(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c2, (q + l * 2 : U32)), n0, n1, c3, q, l), w4(a, T, M4{n0, n1, n2, n3}),
      Equal.cong(Crc32.Ac, Crc32.F4, s => Crc32.f4_k1(s, n0, c2, c3, q, l), Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c1, (q + l : U32)), Crc32.Ac{Arr.AR.toArr(a), Arr.AR.toArr(T), n1}, L.one(a, T, c1, (q + l : U32))),
      Equal.trans(Crc32.F4, Crc32.f4_k2(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c2, (q + l * 2 : U32)), n0, n1, c3, q, l), Crc32.f4_k3(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c3, (q + l * 3 : U32)), n0, n1, n2), w4(a, T, M4{n0, n1, n2, n3}),
        Equal.cong(Crc32.Ac, Crc32.F4, s => Crc32.f4_k2(s, n0, n1, c3, q, l), Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c2, (q + l * 2 : U32)), Crc32.Ac{Arr.AR.toArr(a), Arr.AR.toArr(T), n2}, L.one(a, T, c2, (q + l * 2 : U32))),
        Equal.cong(Crc32.Ac, Crc32.F4, s => Crc32.f4_k3(s, n0, n1, n2), Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c3, (q + l * 3 : U32)), Crc32.Ac{Arr.AR.toArr(a), Arr.AR.toArr(T), n3}, L.one(a, T, c3, (q + l * 3 : U32))))))

def m_go(n: Nat, +a: Arr.D.BT, +T: Arr.D.BT, m: M4, +q: U32, +l: U32) -> M4:
  match n:
    case 0n:
      m
    case 1n+p:
      m_go(p, a, T, m_round(a, T, m, q, l), (q + 1 : U32), l)

def L.go(n: Nat, +a: Arr.D.BT, +T: Arr.D.BT, m: M4, +q: U32, +l: U32) -> {Crc32.f4_go(n, w4(a, T, m), q, l) == w4(a, T, m_go(n, a, T, m, q, l)) : Crc32.F4}:
  match n m:
    case 0n M4{c0, c1, c2, c3}:
      {==}
    case 1n+p M4{+c0, +c1, +c2, +c3}:
      +m2 = m_round(a, T, M4{c0, c1, c2, c3}, q, l)
      Equal.trans(Crc32.F4, Crc32.f4_go(p, Crc32.f4_k0(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c0, q), c1, c2, c3, q, l), (q + 1 : U32), l), Crc32.f4_go(p, w4(a, T, m2), (q + 1 : U32), l), w4(a, T, m_go(p, a, T, m2, (q + 1 : U32), l)),
        Equal.cong(Crc32.F4, Crc32.F4, s => Crc32.f4_go(p, s, (q + 1 : U32), l), Crc32.f4_k0(Crc32.one(Arr.AR.toArr(a), Arr.AR.toArr(T), c0, q), c1, c2, c3, q, l), w4(a, T, m2), L.round(a, T, c0, c1, c2, c3, q, l)),
        L.go(p, a, T, m2, (q + 1 : U32), l))

# the four registers joined
def m_ft(m: M4, +len: U32) -> U32:
  match m:
    case M4{c0, c1, c2, c3}:
      +x = Crc32.xpow8(len)
      Crc32.comb(x, Crc32.comb(x, Crc32.comb(x, c0, c1), c2), c3)

def L.ft(+a: Arr.D.BT, +T: Arr.D.BT, m: M4, +len: U32) -> {Crc32.f4_ft(w4(a, T, m), len) == Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_ft(m, len)} : Crc32.Ft}:
  match m:
    case M4{c0, c1, c2, c3}:
      {==}

# The whole of fast_go
# --------------------

# fast_go's body with the table as a parameter
def fg_T(a: Array<U32>, tb: Array<U32>, +start: U32, +h: U32, +n: U32, +prior: U32) -> Array<U32> & U32:
  +w = ((n - h) >> 2n : U32)
  +m = ((n - h) .&. 3 : U32)
  +j = (start + h : U32)
  +q = (j >> 2n : U32)
  +l = (w >> 2n : U32)
  Crc32.ft_fin(Crc32.ft_bytes(U32.to_nat(m), Crc32.ft_words(U32.to_nat((w - (l << 2n) : U32)), Crc32.f4_ft(Crc32.f4_go(U32.to_nat(l), Crc32.f4_of(Crc32.ft_bytes(U32.to_nat(h), Crc32.Ft{a, tb, (prior .^. 4294967295 : U32)}, start)), q, l), (l << 2n : U32)), (q + (l << 2n) : U32)), (j + (w << 2n) : U32)))

def m_fg(+a: Arr.D.BT, +T: Arr.D.BT, +start: U32, +h: U32, +n: U32, +prior: U32) -> U32:
  +w = ((n - h) >> 2n : U32)
  +m = ((n - h) .&. 3 : U32)
  +j = (start + h : U32)
  +q = (j >> 2n : U32)
  +l = (w >> 2n : U32)
  +k1 = m_bytes(U32.to_nat(h), a, T, (prior .^. 4294967295 : U32), start)
  +k2 = m_ft(m_go(U32.to_nat(l), a, T, M4{k1, 0, 0, 0}, q, l), (l << 2n : U32))
  +k3 = m_words(U32.to_nat((w - (l << 2n) : U32)), a, T, k2, (q + (l << 2n) : U32))
  (m_bytes(U32.to_nat(m), a, T, k3, (j + (w << 2n) : U32)) .^. 4294967295 : U32)

# the stages, from the last
def P5(+Mb: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +j: U32) -> {Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, j)) == (Arr.AR.toArr(a), (m_bytes(Mb, a, T, c, j) .^. 4294967295 : U32)) : Array<U32> & U32}:
  Equal.cong(Crc32.Ft, Array<U32> & U32, s => Crc32.ft_fin(s), Crc32.ft_bytes(Mb, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, j), Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), m_bytes(Mb, a, T, c, j)}, L.bytes(Mb, a, T, c, j))

def P4(+Mb: Nat, +Wn: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +q: U32, +j: U32) -> {Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, q), j)) == (Arr.AR.toArr(a), (m_bytes(Mb, a, T, m_words(Wn, a, T, c, q), j) .^. 4294967295 : U32)) : Array<U32> & U32}:
  +c2 = m_words(Wn, a, T, c, q)
  Equal.trans(Array<U32> & U32, Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, q), j)), Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c2}, j)), (Arr.AR.toArr(a), (m_bytes(Mb, a, T, c2, j) .^. 4294967295 : U32)),
    Equal.cong(Crc32.Ft, Array<U32> & U32, s => Crc32.ft_fin(Crc32.ft_bytes(Mb, s, j)), Crc32.ft_words(Wn, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, q), Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c2}, L.words(Wn, a, T, c, q)),
    P5(Mb, a, T, c2, j))

def P3(+Mb: Nat, +Wn: Nat, +a: Arr.D.BT, +T: Arr.D.BT, m: M4, +len: U32, +q: U32, +j: U32) -> {Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(w4(a, T, m), len), q), j)) == (Arr.AR.toArr(a), (m_bytes(Mb, a, T, m_words(Wn, a, T, m_ft(m, len), q), j) .^. 4294967295 : U32)) : Array<U32> & U32}:
  match m:
    case M4{+c0, +c1, +c2, +c3}:
      +k = m_ft(M4{c0, c1, c2, c3}, len)
      P4(Mb, Wn, a, T, k, q, j)

def P2(+Mb: Nat, +Wn: Nat, +Ln: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +q0: U32, +l: U32, +len: U32, +q: U32, +j: U32) -> {Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(Crc32.f4_go(Ln, Crc32.f4_of(Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}), q0, l), len), q), j)) == (Arr.AR.toArr(a), (m_bytes(Mb, a, T, m_words(Wn, a, T, m_ft(m_go(Ln, a, T, M4{c, 0, 0, 0}, q0, l), len), q), j) .^. 4294967295 : U32)) : Array<U32> & U32}:
  +g = m_go(Ln, a, T, M4{c, 0, 0, 0}, q0, l)
  Equal.trans(Array<U32> & U32, Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(Crc32.f4_go(Ln, w4(a, T, M4{c, 0, 0, 0}), q0, l), len), q), j)), Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(w4(a, T, g), len), q), j)), (Arr.AR.toArr(a), (m_bytes(Mb, a, T, m_words(Wn, a, T, m_ft(g, len), q), j) .^. 4294967295 : U32)),
    Equal.cong(Crc32.F4, Array<U32> & U32, s => Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(s, len), q), j)), Crc32.f4_go(Ln, w4(a, T, M4{c, 0, 0, 0}), q0, l), w4(a, T, g), L.go(Ln, a, T, M4{c, 0, 0, 0}, q0, l)),
    P3(Mb, Wn, a, T, g, len, q, j))

def P1(+Mb: Nat, +Wn: Nat, +Ln: Nat, +Hn: Nat, +a: Arr.D.BT, +T: Arr.D.BT, +c: U32, +s: U32, +q0: U32, +l: U32, +len: U32, +q: U32, +j: U32) -> {Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(Crc32.f4_go(Ln, Crc32.f4_of(Crc32.ft_bytes(Hn, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, s)), q0, l), len), q), j)) == (Arr.AR.toArr(a), (m_bytes(Mb, a, T, m_words(Wn, a, T, m_ft(m_go(Ln, a, T, M4{m_bytes(Hn, a, T, c, s), 0, 0, 0}, q0, l), len), q), j) .^. 4294967295 : U32)) : Array<U32> & U32}:
  +k1 = m_bytes(Hn, a, T, c, s)
  Equal.trans(Array<U32> & U32, Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(Crc32.f4_go(Ln, Crc32.f4_of(Crc32.ft_bytes(Hn, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, s)), q0, l), len), q), j)), Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(Crc32.f4_go(Ln, Crc32.f4_of(Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), k1}), q0, l), len), q), j)), (Arr.AR.toArr(a), (m_bytes(Mb, a, T, m_words(Wn, a, T, m_ft(m_go(Ln, a, T, M4{k1, 0, 0, 0}, q0, l), len), q), j) .^. 4294967295 : U32)),
    Equal.cong(Crc32.Ft, Array<U32> & U32, z => Crc32.ft_fin(Crc32.ft_bytes(Mb, Crc32.ft_words(Wn, Crc32.f4_ft(Crc32.f4_go(Ln, Crc32.f4_of(z), q0, l), len), q), j)), Crc32.ft_bytes(Hn, Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), c}, s), Crc32.Ft{Arr.AR.toArr(a), Arr.AR.toArr(T), k1}, L.bytes(Hn, a, T, c, s)),
    P2(Mb, Wn, Ln, a, T, k1, q0, l, len, q, j))

def FG(+a: Arr.D.BT, +T: Arr.D.BT, +start: U32, +h: U32, +n: U32, +prior: U32) -> {fg_T(Arr.AR.toArr(a), Arr.AR.toArr(T), start, h, n, prior) == (Arr.AR.toArr(a), m_fg(a, T, start, h, n, prior)) : Array<U32> & U32}:
  +w = ((n - h) >> 2n : U32)
  +m = ((n - h) .&. 3 : U32)
  +j = (start + h : U32)
  +q = (j >> 2n : U32)
  +l = (w >> 2n : U32)
  P1(U32.to_nat(m), U32.to_nat((w - (l << 2n) : U32)), U32.to_nat(l), U32.to_nat(h), a, T, (prior .^. 4294967295 : U32), start, q, l, (l << 2n : U32), (q + (l << 2n) : U32), (j + (w << 2n) : U32))

# C
# -

# the CRC fast computes, on the trees
def CV(+t: Arr.D.BT, +start: U32, +n: U32, +prior: U32) -> U32:
  +h = ((4 - (start .&. 3)) .&. 3 : U32)
  m_fg(t, tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256), start, Crc32.pick(U32.is_lt(h, n), h, n), n, prior)

# Crc32.fast keeps the array it checks (any tree, no perfection needed)
def fast.ok(+t: Arr.D.BT, +s: U32, +n: U32, +c: U32) -> {Crc32.fast(Arr.AR.toArr(t), s, n, c) == (Arr.AR.toArr(t), CV(t, s, n, c)) : Array<U32> & U32}:
  +h0 = ((4 - (s .&. 3)) .&. 3 : U32)
  +H = Crc32.pick(U32.is_lt(h0, n), h0, n)
  Equal.trans(Array<U32> & U32, fg_T(Arr.AR.toArr(t), Crc32.table(), s, H, n, c), fg_T(Arr.AR.toArr(t), Arr.AR.toArr(tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256)), s, H, n, c), (Arr.AR.toArr(t), CV(t, s, n, c)),
    Equal.cong(Array<U32>, Array<U32> & U32, x => fg_T(Arr.AR.toArr(t), x, s, H, n, c), Crc32.table(), Arr.AR.toArr(tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256)), table.ok()),
    FG(t, tabkm(768n, tab0m(256n, Pk.Zt(10n), 0), 256), s, H, n, c))
