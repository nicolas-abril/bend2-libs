#!/usr/bin/env python3
# gen_spec_witness.py OUT.bend -- writes, for a few DEFLATE streams made by
# zlib, a Bend proof that SPEC.bend's relation accepts them: for each
# stream, a def W<i>() -> S.Inflate<BYTES, OUT, TAIL> whose body is the
# derivation (every block, symbol and extra field of the stream, decoded
# here in Python). `bend OUT.bend` checking means the specification
# accepts what zlib writes and decodes it to what zlib was given.
import sys
import zlib

ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]
LBASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
LEXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]
DBASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
DEXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]
FIXED_LL = [8] * 144 + [9] * 112 + [7] * 24 + [8] * 8
FIXED_DL = [5] * 32


def canon(lens):
    count = [0] * 16
    for l in lens:
        if l:
            count[l] += 1
    code, nxt = 0, [0] * 16
    for b in range(1, 16):
        code = (code + count[b - 1]) << 1
        nxt[b] = code
    table = {}
    for s, l in enumerate(lens):
        if l:
            c = nxt[l]
            nxt[l] += 1
            table[tuple((c >> (l - 1 - i)) & 1 for i in range(l))] = s
    return table


def blist(bs):
    return "[" + ", ".join("True{}" if b else "False{}" for b in bs) + "]"


def ulist(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


class W:
    """One stream's derivation. B<k>_<i>() is the bit string from bit i on."""

    def __init__(self, k, data):
        self.k = k
        self.bits = [(b >> i) & 1 for b in data for i in range(8)]
        self.pos = 0

    def at(self, i):
        return "B%d_%d()" % (self.k, i)

    def read(self, n):
        i = self.pos
        ex = self.bits[i:i + n]
        self.pos += n
        v = sum(b << j for j, b in enumerate(ex))
        term = "S.Bits{%s, {==}, {==}, {==}}" % blist(ex)
        return v, term

    def sym(self, lens):
        table = canon(lens)
        i, cw = self.pos, ()
        while cw not in table:
            cw += (self.bits[self.pos],)
            self.pos += 1
            if len(cw) > 15:
                sys.exit("bad code")
        return table[cw], "S.Sym{%s, {==}, {==}}" % blist(cw)

    def codes(self, ll, dl, out):
        # the chain, built back to front once the symbols are known
        steps = []
        while True:
            i = self.pos
            s, st = self.sym(ll)
            if s < 256:
                out.append(s)
                steps.append(("lit", s, st, self.at(self.pos)))
            elif s == 256:
                steps.append(("stop", st))
                break
            else:
                b1 = self.at(self.pos)
                e, et = self.read(LEXT[s - 257])
                b2 = self.at(self.pos)
                dc, dt = self.sym(dl)
                b3 = self.at(self.pos)
                f, ft = self.read(DEXT[dc])
                b4 = self.at(self.pos)
                L, D = LBASE[s - 257] + e, DBASE[dc] + f
                assert D <= len(out)
                for _ in range(L):
                    out.append(out[-D])
                steps.append(("ref", s, b1, st, e, b2, et, dc, b3, dt, f, b4, ft))
        term = None
        for st in reversed(steps):
            if st[0] == "stop":
                term = "S.Stop{%s, {==}}" % st[1]
            elif st[0] == "lit":
                _, x, s, b1 = st
                term = "S.Lit{%d, %s, %s, {==}, %s}" % (x, b1, s, term)
            else:
                _, c, b1, s, e, b2, et, dc, b3, dt, f, b4, ft = st
                term = "S.Ref{%d, %s, %s, %d, %s, %s, {==}, %d, %s, %s, {==}, %d, %s, %s, {==}, %s}" % (
                    c, b1, s, e, b2, et, dc, b3, dt, f, b4, ft, term)
        return term

    def block(self, out):
        t0 = self.pos
        bt, tt = self.read(2)
        b1 = self.at(self.pos)
        if bt == 0:
            npad = (-self.pos) % 8
            pad = self.bits[self.pos:self.pos + npad]
            self.pos += npad
            b2 = self.at(self.pos)
            ln, lt = self.read(16)
            b3 = self.at(self.pos)
            nl, nt = self.read(16)
            b4 = self.at(self.pos)
            assert nl == ln ^ 0xFFFF and self.pos % 8 == 0
            ys = [sum(self.bits[self.pos + 8 * j + i] << i for i in range(8)) for j in range(ln)]
            self.pos += 8 * ln
            out.extend(ys)
            return "S.Stored{%s, %s, %s, %s, {==}, {==}, {==}, %d, %s, %s, %d, %s, %s, {==}, %s, {==}, {==}, {==}, {==}}" % (
                b1, tt, blist(pad), b2, ln, b3, lt, nl, b4, nt, ulist(ys))
        if bt == 1:
            k = self.codes(FIXED_LL, FIXED_DL, out)
            return "S.Fixed{%s, %s, %s}" % (b1, tt, k)
        assert bt == 2
        hlit, h1 = self.read(5)
        b2 = self.at(self.pos)
        hdist, h2 = self.read(5)
        b3 = self.at(self.pos)
        hclen, h3 = self.read(4)
        b4 = self.at(self.pos)
        cs, fields = [], []
        for _ in range(hclen + 4):
            v, vt = self.read(3)
            cs.append(v)
            fields.append((v, vt, self.at(self.pos)))
        b5 = self.at(self.pos)
        fterm = "S.FNil{{==}, {==}, {==}}"
        for j in reversed(range(len(fields))):
            v, vt, nb = fields[j]
            fterm = "S.FCon{%d, %s, %s, %dn, {==}, %s, {==}, %s}" % (v, nb, vt, len(fields) - j - 1, ulist(cs[j + 1:]), fterm)
        cl = [0] * 19
        for o, c in zip(ORDER, cs):
            cl[o] = c
        n = hlit + 258 + hdist
        ls, lsteps, prev = [], [], None
        while len(ls) < n:
            s, st = self.sym(cl)
            b1s = self.at(self.pos)
            if s < 16:
                lsteps.append(("one", s, b1s, st, len(ls)))
                ls.append(s)
                prev = s
            elif s == 16:
                e, et = self.read(2)
                lsteps.append(("copy", prev, b1s, st, e, self.at(self.pos), et, len(ls)))
                ls += [prev] * (3 + e)
            elif s == 17:
                e, et = self.read(3)
                lsteps.append(("zero", 17, b1s, st, e, self.at(self.pos), et, len(ls)))
                ls += [0] * (3 + e)
                prev = 0
            else:
                e, et = self.read(7)
                lsteps.append(("zero", 18, b1s, st, e, self.at(self.pos), et, len(ls)))
                ls += [0] * (11 + e)
                prev = 0
        assert len(ls) == n
        b6 = self.at(self.pos)
        lterm = "S.LNil{{==}, {==}}"
        for st in reversed(lsteps):
            if st[0] == "one":
                _, c, b1s, sy, i = st
                lterm = "S.LOne{%d, %s, %s, {==}, %s, {==}, %s}" % (c, b1s, sy, ulist(ls[i + 1:]), lterm)
            elif st[0] == "copy":
                _, p, b1s, sy, e, b2s, et, i = st
                lterm = "S.LCopy{%d, {==}, %s, %s, %d, %s, %s, %s, {==}, %s}" % (p, b1s, sy, e, b2s, et, ulist(ls[i + 3 + e:]), lterm)
            else:
                _, c, b1s, sy, e, b2s, et, i = st
                cnt = 3 + e if c == 17 else 11 + e
                name = "LZero" if c == 17 else "LZeros"
                lterm = "S.%s{%s, %s, %d, %s, %s, %s, {==}, %s}" % (name, b1s, sy, e, b2s, et, ulist(ls[i + cnt:]), lterm)
        k = self.codes(ls[:hlit + 257], ls[hlit + 257:], out)
        return "S.Dynamic{%s, %s, %d, %s, %s, {==}, %d, %s, %s, %d, %s, %s, %s, %s, %s, {==}, %s, %s, %s, {==}, {==}, {==}, %s}" % (
            b1, tt, hlit, b2, h1, hdist, b3, h2, hclen, b4, h3, ulist(cs), b5, fterm, ulist(ls), b6, lterm, k)

    def stream(self):
        out, blocks = [], []
        while True:
            fin, ft = self.read(1)
            b1 = self.at(self.pos)
            blk = self.block(out)
            blocks.append((fin, ft, b1, blk, self.at(self.pos), list(out)))
            if fin:
                break
        term = None
        for fin, ft, b1, blk, b2, mid in reversed(blocks):
            if fin:
                term = "S.Last{%s, %s, %s}" % (b1, ft, blk)
            else:
                term = "S.More{%s, %s, %s, %s, %s, %s}" % (b1, ft, ulist(mid), b2, blk, term)
        return term, out


def emit(k, data, tail, f):
    w = W(k, data)
    term, out = w.stream()
    used = (w.pos + 7) // 8
    assert used == len(data), (used, len(data))
    nbits = len(w.bits)
    # defs come before their uses: the last suffix first
    f.write("def B%d_%d() -> List<&2, Bool>:\n  []\n\n" % (k, nbits))
    for i in reversed(range(nbits)):
        f.write("def B%d_%d() -> List<&2, Bool>:\n  %s <> B%d_%d()\n\n" % (k, i, "True{}" if w.bits[i] else "False{}", k, i + 1))
    f.write("def BYTES%d() -> List<&2, U32>:\n  %s\n\n" % (k, ulist(list(data) + list(tail))))
    f.write("def OUT%d() -> List<&2, U32>:\n  %s\n\n" % (k, ulist(out)))
    f.write("def TAIL%d() -> List<&2, U32>:\n  %s\n\n" % (k, ulist(tail)))
    f.write("def W%d() -> S.Inflate<BYTES%d(), OUT%d(), TAIL%d()>:\n  S.Inflate{%dn, {==}, %s, %s, {==}, {==}}\n\n" % (
        k, k, k, k, len(data), w.at(w.pos), term))
    return out


def raw(data, level, chunks=None):
    c = zlib.compressobj(level, zlib.DEFLATED, -15)
    if chunks is None:
        return c.compress(data) + c.flush()
    z = b""
    for ch in chunks[:-1]:
        z += c.compress(ch) + c.flush(zlib.Z_SYNC_FLUSH)
    return z + c.compress(chunks[-1]) + c.flush()


TEXT = (b"It is a truth universally acknowledged, that a single man in possession "
        b"of a good fortune, must be in want of a wife. However little known the "
        b"feelings or views of such a man may be on his first entering a "
        b"neighbourhood, this truth is so well fixed in the minds of the "
        b"surrounding families, that he is considered the rightful property of "
        b"some one or other of their daughters.")

def letters(n):
    # n pseudo-random lowercase letters (a fixed LCG): zlib codes them with
    # a dynamic block whose code lengths use repeat code 16
    x, out = 1, bytearray()
    for _ in range(n):
        x = (x * 1103515245 + 12345) & 0x7fffffff
        out.append(ord('a') + (x >> 16) % 26)
    return bytes(out)


CASES = [
    # (what, input, stream, bytes after the stream)
    ("stored", b"hi!", raw(b"hi!", 0), b""),
    ("fixed, a literal", b"a", raw(b"a", 9), b""),
    ("fixed, an overlapping copy", b"a" * 20, raw(b"a" * 20, 9), b""),
    ("dynamic", TEXT, raw(TEXT, 9), b""),
    ("dynamic, code lengths with repeat code 16", letters(60), raw(letters(60), 9), b""),
    ("two blocks, a copy into the first, a sync flush's empty stored block, a tail",
     b"abcdefgh" * 2, raw(b"abcdefgh" * 2, 9, [b"abcdefgh", b"abcdefgh"]), b"\x01\x02"),
]


def main():
    out = sys.argv[1]
    with open(out, "w") as f:
        f.write("# Generated by gen_spec_witness.py: zlib's output, accepted by SPEC.bend.\n")
        f.write("import Base\nimport ../SPEC.bend as S\n\n")
        for k, (what, data, z, tail) in enumerate(CASES):
            f.write("# %d: %s (zlib, %d bytes)\n" % (k, what, len(z)))
            got = emit(k, z, tail, f)
            assert bytes(got) == data, what
            assert zlib.decompress(z, -15) == data
    print("wrote", out, len(CASES), "streams")


if __name__ == "__main__":
    main()
