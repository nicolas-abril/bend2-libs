#!/usr/bin/env python3
# wdrive.bend against zlib on DEFLATE streams cut short: every byte cut and
# every bit cut (the bits past the cut zeroed) of several valid streams,
# and each stream whole and with a tail. A drive must say done exactly
# when zlib finds the stream's end, and then end where zlib does.
# Usage: python3 wdrive_cut.py BIN SCRATCH [FILE...]
#   BIN: wdrive_cut.bend built (bend wdrive_cut.bend -o BIN)
#   FILE: more raw DEFLATE streams to cut (each whole, or with a tail)
import os, subprocess, sys, zlib

def raw(data, level=6, strategy=zlib.Z_DEFAULT_STRATEGY, wbits=-15):
    c = zlib.compressobj(level, zlib.DEFLATED, wbits, 9, strategy)
    return c.compress(data) + c.flush()

def streams():
    text = b"".join(b"line %d of a small text, with words that repeat: deflate window\n" % i for i in range(60))
    rnd = bytes((i * 2654435761 >> 13) & 255 for i in range(700))
    yield "empty", raw(b"")
    yield "a", raw(b"a", strategy=zlib.Z_FIXED)
    yield "fixed", raw(text[:600], strategy=zlib.Z_FIXED)
    yield "stored", raw(rnd[:300], level=0)
    yield "dyn6", raw(text, 6)
    yield "dyn1", raw(text, 1)
    yield "huff", raw(text[:900], strategy=zlib.Z_HUFFMAN_ONLY)
    yield "rle", raw(b"ab" * 300 + rnd[:200], strategy=zlib.Z_RLE)
    # several blocks: a full flush between them, then a final block
    c = zlib.compressobj(6, zlib.DEFLATED, -15)
    yield "multi", c.compress(text[:1500]) + c.flush(zlib.Z_FULL_FLUSH) + c.compress(rnd[:200]) + c.flush()

def verdict(data):
    d = zlib.decompressobj(-15)
    try:
        d.decompress(data)
    except zlib.error:
        return (0, 0)
    if not d.eof:
        return (0, 0)
    return (1, len(data) - len(d.unused_data))

def cases(name, s):
    yield (name, "whole", s)
    yield (name, "tail", s + b"\x00\x11\x22\x33\x44\x55\x66\x77")
    for k in range(len(s)):
        yield (name, "byte %d" % k, s[:k])
    for b in range(8 * len(s)):
        if b % 8:
            k = (b + 7) // 8
            yield (name, "bit %d" % b, s[:k - 1] + bytes([s[k - 1] & ((1 << (b % 8)) - 1)]))

def main():
    binp, scratch = sys.argv[1], sys.argv[2]
    ss = list(streams())
    for f in sys.argv[3:]:
        ss.append((os.path.basename(f), open(f, "rb").read()))
    cs = [c for n, s in ss for c in cases(n, s)]
    # in batches of about 1 MB of input (the program holds a batch as a list)
    path = os.path.join(scratch, "cut_cases.bin")
    out, i = [], 0
    while i < len(cs):
        j, size = i, 0
        while j < len(cs) and (j == i or size + len(cs[j][2]) < 1 << 20):
            size += len(cs[j][2]); j += 1
        with open(path, "wb") as o:
            for _, _, d in cs[i:j]:
                o.write(len(d).to_bytes(4, "little") + d)
        got = subprocess.run([binp, path], capture_output=True, text=True, check=True).stdout.split("\n")
        if got[0] != "start" or got[j - i + 1] != "end":
            print("BAD OUTPUT for cases %d..%d" % (i, j)); sys.exit(1)
        out += got[1:j - i + 1]
        i = j
    out.append("end")
    bad = cut_rej = cut_all = 0
    for (n, what, d), line in zip(cs, out):
        f = line.split()
        done = [int(x) for x in f[:3]]
        at = int(f[3])
        ok, end = verdict(d)
        cut = what.startswith("byte") or what.startswith("bit")
        if cut:
            cut_all += 1
            cut_rej += not ok
        if done != [ok] * 3 or (ok and at != end):
            bad += 1
            if bad <= 20:
                print("MISMATCH %s %s: drive %s at %d, zlib %d at %d" % (n, what, done, at, ok, end))
    if len(out) < len(cs) + 1 or out[len(cs)] != "end":
        print("SHORT OUTPUT: %d lines for %d cases" % (len(out), len(cs)))
        bad += 1
    print("%d cases (%d cuts, %d of them no stream for zlib), %d mismatches" % (len(cs), cut_all, cut_rej, bad))
    sys.exit(1 if bad else 0)

main()
