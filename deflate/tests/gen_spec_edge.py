#!/usr/bin/env python3
# gen_spec_edge.py OUT.bend -- hand-made DEFLATE streams at the edges of
# what SPEC.bend accepts, for the `complete` law (inflate reads every stream
# the specification accepts). For each stream it writes, as
# gen_spec_witness.py does, a def W<k>() -> S.Inflate<BYTES, OUT, TAIL>
# whose body is the derivation (so checking the file means the
# specification accepts the stream and decodes it to OUT), and main runs
# the real inflate (R.inflate_bytes) on BYTES and prints ok or BAD per
# stream. Large streams (a 32 KiB window) get no derivation, only the run,
# their OUT checked against zlib here.
#
#   python3 tests/gen_spec_edge.py tests/spec_edge.bend
#   bun tools/rchk.ts deflate/tests/spec_edge.bend --run
import sys
import zlib

from gen_spec_witness import W, emit, ulist, ORDER, LBASE, LEXT, DBASE, DEXT, FIXED_LL, FIXED_DL


def canon_codes(lens):
    count = [0] * 16
    for l in lens:
        if l:
            count[l] += 1
    code, nxt = 0, [0] * 16
    for b in range(1, 16):
        code = (code + count[b - 1]) << 1
        nxt[b] = code
    codes = {}
    for s, l in enumerate(lens):
        if l:
            codes[s] = (nxt[l], l)
            nxt[l] += 1
    return codes


def kraft_ok(lens):
    return all(l <= 15 for l in lens) and sum(2 ** (15 - l) for l in lens if l) <= 2 ** 15


class Wr:
    def __init__(self):
        self.bits = []

    def put(self, v, n):
        for i in range(n):
            self.bits.append((v >> i) & 1)

    def bit(self, b):
        self.bits.append(b)

    def code(self, codes, s):
        c, l = codes[s]
        for i in range(l):
            self.bits.append((c >> (l - 1 - i)) & 1)

    def pad_to_byte(self, fill):
        while len(self.bits) % 8:
            self.bits.append(fill)

    def bytes(self, fill=0):
        self.pad_to_byte(fill)
        return bytes(sum(self.bits[8 * j + i] << i for i in range(8)) for j in range(len(self.bits) // 8))


def len_code(L, prefer284=False):
    if L == 258 and not prefer284:
        return 285, 0
    for c in range(28, -1, -1):
        if c == 28:
            continue
        if LBASE[c] <= L < LBASE[c] + (1 << LEXT[c]):
            return 257 + c, L - LBASE[c]
    raise ValueError(L)


def dist_code(D):
    for c in range(29, -1, -1):
        if DBASE[c] <= D:
            return c, D - DBASE[c]


def tokens(w, ll, dl, toks):
    lc, dcs = canon_codes(ll), canon_codes(dl)
    for t in toks:
        if t[0] == "lit":
            w.code(lc, t[1])
        else:
            _, L, D = t
            c, e = len_code(L)
            w.code(lc, c)
            w.put(e, LEXT[c - 257])
            dc, f = dist_code(D)
            w.code(dcs, dc)
            w.put(f, DEXT[dc])
    w.code(lc, 256)


def tok_ref(w, ll, dl, c, e, dc, f):
    # an explicit length code (to write 284 with extra bits 30)
    w.code(canon_codes(ll), c)
    w.put(e, LEXT[c - 257])
    w.code(canon_codes(dl), dc)
    w.put(f, DEXT[dc])


def stored(w, fin, data, padbits):
    w.bit(fin)
    w.put(0, 2)
    while len(w.bits) % 8:
        w.bits.append(padbits)
    w.put(len(data), 16)
    w.put(len(data) ^ 0xFFFF, 16)
    for b in data:
        w.put(b, 8)


def dyn_head(w, fin, ll, dl, cl, rle, hclen=None):
    # cl: the 19 code-length code lengths by symbol; rle: (sym, extra)
    assert len(ll) >= 257 and len(ll) <= 286 and 1 <= len(dl) <= 32
    assert kraft_ok(ll) and kraft_ok(dl) and kraft_ok(cl)
    w.bit(fin)
    w.put(2, 2)
    w.put(len(ll) - 257, 5)
    w.put(len(dl) - 1, 5)
    if hclen is None:
        k = 19
        while k > 4 and cl[ORDER[k - 1]] == 0:
            k -= 1
        hclen = k - 4
    for j in range(hclen + 4, 19):
        assert cl[ORDER[j]] == 0
    w.put(hclen, 4)
    for j in range(hclen + 4):
        w.put(cl[ORDER[j]], 3)
    cc = canon_codes(cl)
    got, prev = [], None
    for s, e in rle:
        w.code(cc, s)
        if s < 16:
            got.append(s)
            prev = s
        elif s == 16:
            w.put(e, 2)
            got += [prev] * (3 + e)
        elif s == 17:
            w.put(e, 3)
            got += [0] * (3 + e)
            prev = 0
        else:
            w.put(e, 7)
            got += [0] * (11 + e)
            prev = 0
    assert got == list(ll) + list(dl), "rle does not give the lengths"


def lens_of(n, d):
    xs = [0] * n
    for s, l in d.items():
        xs[s] = l
    return xs


def case_fixed_empty():
    w = Wr()
    w.bit(1)
    w.put(1, 2)
    tokens(w, FIXED_LL, FIXED_DL, [])
    return w.bytes(1), b""


def case_stored_pad():
    w = Wr()
    stored(w, 1, b"hi", 1)
    return w.bytes(), b""


def case_stored_then_fixed():
    # a stored block whose padding bits are ones, then a fixed block whose
    # copy reaches into it (284 with extra bits 30: length 257), ones after
    w = Wr()
    stored(w, 0, b"abc", 1)
    w.bit(1)
    w.put(1, 2)
    lc = canon_codes(FIXED_LL)
    w.code(lc, ord("d"))
    tok_ref(w, FIXED_LL, FIXED_DL, 284, 30, 2, 0)  # length 257, distance 3
    w.code(lc, 256)
    return w.bytes(1), b"\x07\x08"


def case_hlit286():
    # HLIT 29 (286 codes), 284+30 and 285, a 15-bit literal, a single-code
    # (incomplete) distance code of length 1
    ll = lens_of(286, {97: 1, 256: 2, 284: 3, 285: 4})
    for s in range(10):
        ll[s] = 15
    dl = [1]
    cl = [0] * 19
    for s, l in {0: 2, 1: 3, 2: 3, 3: 3, 4: 3, 15: 3, 18: 3}.items():
        cl[s] = l
    rle = [(15, 0)] * 10 + [(18, 76), (1, 0), (18, 127), (18, 9), (2, 0), (18, 16), (3, 0), (4, 0), (1, 0)]
    w = Wr()
    dyn_head(w, 1, ll, dl, cl, rle)
    lc = canon_codes(ll)
    w.code(lc, 97)
    tok_ref(w, ll, dl, 284, 30, 0, 0)  # 257 a's
    tok_ref(w, ll, dl, 285, 0, 0, 0)   # 258 a's
    w.code(lc, 5)
    w.code(lc, 256)
    return w.bytes(), b""


def case_cross16():
    # repeat code 16 runs from the literal/length lengths into the
    # distance lengths; an incomplete distance code of two lengths 2
    ll = lens_of(286, {98: 2, 256: 2, 284: 2, 285: 2})
    dl = [2, 2]
    cl = [0] * 19
    for s, l in {0: 1, 2: 2, 16: 3, 18: 3}.items():
        cl[s] = l
    rle = [(18, 87), (2, 0), (18, 127), (18, 8), (2, 0), (18, 16), (2, 0), (16, 0)]
    w = Wr()
    dyn_head(w, 1, ll, dl, cl, rle)
    lc = canon_codes(ll)
    w.code(lc, 98)
    tok_ref(w, ll, dl, 284, 0, 0, 0)  # 227 b's
    tok_ref(w, ll, dl, 285, 0, 1, 0)  # 258 at distance 2
    w.code(lc, 256)
    return w.bytes(), b""


def case_no_dist():
    # all distance lengths zero (HDIST 31: 32 of them), literals only
    ll = lens_of(257, {120: 1, 256: 1})
    dl = [0] * 32
    cl = [0] * 19
    for s, l in {0: 1, 1: 2, 18: 2}.items():
        cl[s] = l
    rle = [(18, 109), (1, 0), (18, 124), (1, 0)] + [(18, 21)]
    w = Wr()
    dyn_head(w, 1, ll, dl, cl, rle)
    lc = canon_codes(ll)
    for _ in range(3):
        w.code(lc, 120)
    w.code(lc, 256)
    return w.bytes(), b""


def case_cl_single():
    # an incomplete code-length code with one symbol (9, length 1): every
    # length is 9; literal/length 286 codes, one distance code
    ll = [9] * 286
    dl = [9]
    cl = [0] * 19
    cl[9] = 1
    rle = [(9, 0)] * 287
    w = Wr()
    dyn_head(w, 1, ll, dl, cl, rle)
    lc = canon_codes(ll)
    w.code(lc, ord("x"))
    w.code(lc, ord("y"))
    tok_ref(w, ll, dl, 260, 0, 0, 0)  # length 6 at distance 1
    w.code(lc, 256)
    return w.bytes(), b""


def case_rep_zero():
    # 16 after 17 repeats a zero; HCLEN 15 (all 19 code-length lengths,
    # symbol 15 last in their order); a 15-bit literal
    ll = lens_of(286, {113: 1, 256: 2, 114: 15})
    dl = [0]
    cl = [0] * 19
    for s, l in {0: 2, 1: 3, 2: 3, 15: 3, 16: 3, 17: 3, 18: 3}.items():
        cl[s] = l
    rle = [(17, 7), (16, 3), (18, 86), (1, 0), (15, 0), (18, 127), (17, 0), (2, 0), (18, 18), (0, 0)]
    w = Wr()
    dyn_head(w, 1, ll, dl, cl, rle, hclen=15)
    lc = canon_codes(ll)
    for s in (114, 113, 114):
        w.code(lc, s)
    w.code(lc, 256)
    return w.bytes(), b""


def case_eob_only():
    # a dynamic block with only the end of block (a single-code literal
    # code), after an empty stored block and an empty fixed block
    w = Wr()
    stored(w, 0, b"", 0)
    w.bit(0)
    w.put(1, 2)
    tokens(w, FIXED_LL, FIXED_DL, [])
    ll = lens_of(257, {256: 1})
    dl = [0]
    cl = [0] * 19
    for s, l in {0: 1, 1: 2, 18: 2}.items():
        cl[s] = l
    rle = [(18, 127), (18, 107), (1, 0), (0, 0)]
    dyn_head(w, 1, ll, dl, cl, rle)
    tokens(w, ll, dl, [])
    return w.bytes(1), bytes([0xFF, 0x00])


def case_tail_words():
    # a fixed block followed by tail elements that are not bytes
    w = Wr()
    w.bit(1)
    w.put(1, 2)
    tokens(w, FIXED_LL, FIXED_DL, [("lit", 104), ("lit", 105)])
    return w.bytes(1), [300, 70000, 4294967295]


def far(i):
    return (i * 7 + (i >> 8)) & 255


FAR = """# byte i of the stored block, then the rest
def far(n: Nat, +i: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      rest
    case 1n+p:
      (((i * 7) + (i >> 8n)) .&. 255 : U32) <> far(p, (i + 1 : U32), rest)

"""


def case_far():
    # distance 32768, length 258, across a stored block of 32768 bytes
    data = bytes(far(i) for i in range(32768))
    w = Wr()
    stored(w, 0, data, 1)
    w.bit(1)
    w.put(1, 2)
    tokens(w, FIXED_LL, FIXED_DL, [("ref", 258, 32768), ("ref", 3, 32768), ("lit", 0)])
    return w.bytes(1), b""


SMALL = [
    ("an empty fixed block, ones after it", case_fixed_empty),
    ("a stored block whose padding bits are ones", case_stored_pad),
    ("stored then fixed, ones in both paddings, 284 with extra 30, a tail", case_stored_then_fixed),
    ("HLIT 29, 284+30, 285, 15-bit codes, a single distance code", case_hlit286),
    ("repeat code 16 crossing into the distance lengths", case_cross16),
    ("all 32 distance lengths zero", case_no_dist),
    ("a one-symbol code-length code", case_cl_single),
    ("16 repeating a zero after 17, HCLEN 15", case_rep_zero),
    ("empty stored, empty fixed, end-of-block-only dynamic", case_eob_only),
    ("a tail of non-bytes", case_tail_words),
]
BIG = [
    ("distance 32768 across a 32 KiB stored block", case_far),
]


def zlib_ok(z):
    try:
        d = zlib.decompressobj(-15)
        return d.decompress(z) + d.flush()
    except zlib.error:
        return None


def main():
    out = sys.argv[1]
    runs = []
    with open(out, "w") as f:
        f.write("# Generated by gen_spec_edge.py: hand-made streams at the edges of\n")
        f.write("# SPEC.bend, each with its derivation (W<k>); main runs the real\n")
        f.write("# inflate on them.\n")
        f.write("import Base\nimport ../SPEC.bend as S\nimport ../roundtrip.bend as R\nimport ../../byte-words/lists.bend as BL\n\n")
        for k, (what, mk) in enumerate(SMALL):
            z, tail = mk()
            f.write("# %d: %s (%d bytes)\n" % (k, what, len(z)))
            got = emit(k, z, list(tail), f)
            zo = zlib_ok(z)
            note = "zlib agrees" if zo == bytes(got) else ("zlib rejects" if zo is None else "ZLIB DIFFERS")
            print(k, what, len(z), "bytes ->", len(got), note)
            runs.append((k, "BYTES%d()" % k, "OUT%d()" % k))
        for j, (what, mk) in enumerate(BIG):
            # the stored bytes come from FAR(i), not a literal
            k = len(SMALL) + j
            z, tail = mk()
            zo = zlib_ok(z)
            assert zo is not None
            got = W(k, z).stream()[1]
            assert bytes(got) == zo
            assert list(z[5:5 + 32768]) == [far(i) for i in range(32768)]
            assert got[:32768] == [far(i) for i in range(32768)]
            print(k, what, len(z), "bytes ->", len(got), "zlib agrees (no derivation)")
            f.write("# %d: %s (%d bytes, no derivation)\n" % (k, what, len(z)))
            f.write(FAR)
            f.write("def BYTES%d() -> List<&2, U32>:\n  List.append(&2, U32, %s, far(32768n, 0, %s))\n\n" % (k, ulist(z[:5]), ulist(list(z[5 + 32768:]) + list(tail))))
            f.write("def OUT%d() -> List<&2, U32>:\n  far(32768n, 0, %s)\n\n" % (k, ulist(got[32768:])))
            runs.append((k, "BYTES%d()" % k, "OUT%d()" % k))
        f.write(EQ)
        f.write("def main() -> IO(Unit):\n  do IO<Unit>:\n")
        for k, b, o in runs:
            f.write("    Unit <- say(%d, eq(R.inflate_bytes(%s, BL.len(%s)), %s))\n" % (k, b, o, o))
        f.write("    IO.pure(Unit, Unit{})\n")
    print("wrote", out)


EQ = """def eq_go(xs: List<&2, U32>, ys: List<&2, U32>, ok: Bool) -> Bool:
  match xs, ys, ok:
    case k1, k2, False{}:
      False{}
    case Nil{}, Nil{}, True{}:
      True{}
    case Con{x, xt}, Con{y, yt}, True{}:
      eq_go(xt, yt, U32.is_eq(x, y))
    case Nil{}, Con{y, yt}, True{}:
      False{}
    case Con{x, xt}, Nil{}, True{}:
      False{}

def eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  eq_go(xs, ys, True{})

def say(+k: U32, ok: Bool) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ U32.show(k))
    case False{}:
      IO.print("BAD " ++ U32.show(k))

"""

if __name__ == "__main__":
    main()
