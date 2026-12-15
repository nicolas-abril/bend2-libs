#!/usr/bin/env python3
"""Writes out deflate.bend's fixed_rich(): the two Huffman tables of RFC
1951's fixed block, as huf_build and then hs_rich make them, as trees;
and proof/hfix.bend's FLT(), the fixed literal/length lengths' tree.

A conversion that unfolds fixed_rich() then walks one constant instead
of running huf_build (twice: once a side). The tables are computed here by
a transcription of deflate.bend's huf_build (cnt_loop, offs_loop,
place_loop, hfast_of) and hs_rich (rf_loop), on the fixed lengths (8 up
to 143, 9 to 255, 7 to 279, 8 to 287 in a depth-9 array; 5 for all of a
depth-5 array). The checker confirms them: proof/hfix.bend's FT proves the tables equal to
the spec's (counts and symbols of fixlit / fixdst, and rf_loop on hfast_of
over the lengths' trees), and FL.mirr that FLT mirrors fixlit.

    python3 proof/gen_fixtab.py          # rewrite both defs
    python3 proof/gen_fixtab.py --check  # fail if either differs
"""
import os, re, sys

M = 0xFFFFFFFF
D = os.path.dirname(os.path.abspath(__file__)) + "/../"


def arr_new(d, v):
    return [v] * (1 << d)


def aset(a, i, v):
    a[i & (len(a) - 1)] = v & M


def aget(a, i):
    return a[i & (len(a) - 1)]


def hrev(n, c):
    acc = 0
    for _ in range(n):
        acc = ((acc << 1) | (c & 1)) & M
        c >>= 1
    return acc


def hfast_of(lens, cnt, n):
    cnt = list(cnt)
    aset(cnt, 0, 0)
    nxt = arr_new(4, 0)
    code = 0
    for l in range(15):
        cd = ((code + aget(cnt, l)) << 1) & M
        aset(nxt, l + 1, cd)
        code = cd
    fast = arr_new(9, 0)
    for i in range(n):
        l = aget(lens, i)
        if l != 0 and l <= 9:
            cc = aget(nxt, l)
            rev = hrev(l, cc)
            count = 1 << (9 - l)
            aset(nxt, l, cc + 1)
            at = rev
            for _ in range(count):
                aset(fast, at, (l << 16) | i)
                at = (at + (1 << l)) & M
    return fast


def huf_build(lens, n):
    cnt = arr_new(4, 0)
    for i in range(n):
        l = aget(lens, i)
        aset(cnt, l, aget(cnt, l) + 1)
    aset(cnt, 0, 0)
    offs = arr_new(4, 0)
    o = 0
    for l in range(1, 16):
        o = (o + aget(cnt, l)) & M
        aset(offs, l + 1, o)
    sym = arr_new(9, 0)
    for i in range(n):
        l = aget(lens, i)
        if l != 0:
            oo = aget(offs, l)
            aset(offs, l, oo + 1)
            aset(sym, oo, i)
    return (cnt, sym, hfast_of(lens, cnt, n))


def len_base(c):
    e = ((c - 4) & M) >> 2
    return c + 3 if c < 8 else 258 if c == 28 else 3 + (1 << (e + 2)) + ((c - (4 * e + 4)) << e)


def len_extra(c):
    return 0 if c < 8 or c == 28 else (c - 4) >> 2


def dist_base(c):
    return c + 1 if c < 4 else 1 + (1 << (((c - 2) >> 1) + 1)) + ((c & 1) << ((c - 2) >> 1))


def dist_extra(c):
    return 0 if c < 4 else (c - 2) >> 1


def rich(dist, i):
    if dist:
        return (dist_base(i) | dist_extra(i) << 16) & 67108863
    return i if i < 257 else 4096 | len_extra(i - 257) << 9 | len_base(i - 257)


def huf_rich(h, dist):
    cnt, sym, fast = h
    return (cnt, sym, [0 if v == 0 else rich(dist, v & 65535) << 4 | v >> 16 for v in fast])


def fix_len(i):
    return 8 if i <= 143 else 9 if i <= 255 else 7 if i <= 279 else 8


def tree(a):
    if len(a) == 1:
        return "ALeaf{%d}" % a[0]
    h = len(a) // 2
    return "ANode{%s, %s}" % (tree(a[:h]), tree(a[h:]))


def huf(t):
    return "Huf{%s, %s, %s}" % tuple(tree(x) for x in t)


lit = arr_new(9, 0)
for i in range(288):
    aset(lit, i, fix_len(i))
LIT = huf_build(lit, 288)
DST = huf_build(arr_new(5, 5), 30)

# sanity: the canonical fixed codes (RFC 1951 3.2.6)
assert LIT[0][7] == 24 and LIT[0][8] == 152 and LIT[0][9] == 112
assert LIT[1][:3] == [256, 257, 258] and LIT[1][24] == 0 and LIT[1][168] == 280 and LIT[1][176] == 144
assert DST[0][5] == 30 and DST[1][:30] == list(range(30))

def bt(a):
    if len(a) == 1:
        return "Arr.BTL{%d}" % a[0]
    h = len(a) // 2
    return "Arr.BTN{%s, %s}" % (bt(a[:h]), bt(a[h:]))


# the def in deflate.bend, and the lengths' tree in proof/hfix.bend
OUT = [("deflate.bend", "def fixed_rich() -> Hs:\n", "  Hs{%s, %s}\n" % (huf(huf_rich(LIT, False)), huf(huf_rich(DST, True)))),
       ("proof/hfix.bend", "def FLT() -> Arr.D.BT:\n", "  %s\n" % bt(lit))]
bad = False
for f, head, body in OUT:
    src = open(D + f).read()
    a = src.index(head) + len(head)
    b = src.index("\n", a) + 1
    if "--check" in sys.argv:
        if src[a:b] != body:
            print("%s: %s is not the computed table" % (f, head.split("(")[0][4:]))
            bad = True
    else:
        open(D + f, "w").write(src[:a] + body + src[b:])
if bad:
    sys.exit(1)
if "--check" in sys.argv:
    print("ok")
