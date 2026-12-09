#!/usr/bin/env python3
# gen_spec_witness.py OUT.bend -- writes, for a few gzip files made by
# gzip(1), Python's gzip module and by hand (every optional header field,
# two members), a Bend proof that SPEC.bend's relation accepts each and
# decodes it to what was compressed. Several are multi-member: their
# derivations are G.Many. The compressed data's derivations
# come from gralha-deflate's tests/gen_spec_witness.py.
import gzip
import importlib.util
import io
import os
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = os.path.dirname(os.path.realpath(__file__))
spec = importlib.util.spec_from_file_location("dw", os.path.join(HERE, "..", "..", "deflate", "tests", "gen_spec_witness.py"))
dw = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dw)


def parse(data):
    """The members of a gzip file: (flg, mtime, xfl, os, ex, nm, cm, c16, z, crc, isize)."""
    out, i = [], 0
    while i < len(data):
        assert data[i:i + 3] == b"\x1f\x8b\x08"
        flg = data[i + 3]
        mtime = list(data[i + 4:i + 8])
        xfl, osb = data[i + 8], data[i + 9]
        j = i + 10
        ex = nm = cm = c16 = b""
        if flg & 4:
            xlen = data[j] | data[j + 1] << 8
            ex = data[j:j + 2 + xlen]
            j += 2 + xlen
        if flg & 8:
            k = data.index(0, j)
            nm = data[j:k + 1]
            j = k + 1
        if flg & 16:
            k = data.index(0, j)
            cm = data[j:k + 1]
            j = k + 1
        if flg & 2:
            c16 = data[j:j + 2]
            j += 2
        d = zlib.decompressobj(-15)
        body = d.decompress(data[j:])
        zlen = len(data) - j - len(d.unused_data)
        z = data[j:j + zlen]
        k = j + zlen
        crc, isize = struct.unpack("<II", data[k:k + 8])
        assert crc == zlib.crc32(body) and isize == len(body) % 2 ** 32
        out.append(dict(flg=flg, mtime=mtime, xfl=xfl, os=osb, ex=ex, nm=nm, cm=cm, c16=c16, z=z, body=body, start=i, rest=j, end=k + 8))
        i = k + 8
    return out


def ulist(xs):
    return dw.ulist(list(xs))


def emit(k, data, f):
    ms = parse(data)
    terms = []
    for m_i, m in enumerate(ms):
        tag = k * 10 + m_i
        buf = io.StringIO()
        after = data[m["rest"] + len(m["z"]):]
        dw.emit(tag, m["z"], after, buf)
        f.write(buf.getvalue().replace("S.", "D."))
        hdr_end = m["rest"]
        f.write("def MB%d() -> List<&2, U32>:\n  %s\n\n" % (tag, ulist(data[m["start"]:])))
        f.write("def MO%d() -> List<&2, U32>:\n  %s\n\n" % (tag, ulist(m["body"])))
        f.write("def MT%d() -> List<&2, U32>:\n  %s\n\n" % (tag, ulist(data[m["end"]:])))
        f.write("def M%d() -> G.Member<MB%d(), MO%d(), MT%d()>:\n  G.Member{%d, {==}, %s, {==}, %d, %d, %s, {==}, %s, {==}, %s, {==}, {==}, %s, {==}, BYTES%d(), {==}, TAIL%d(), W%d(), {==}}\n\n" % (
            tag, tag, tag, tag, m["flg"], ulist(m["mtime"]), m["xfl"], m["os"], ulist(m["ex"]), ulist(m["nm"]), ulist(m["cm"]), ulist(m["c16"]), tag, tag, tag))
        terms.append(tag)
    whole = b"".join(m["body"] for m in ms)
    # the file's derivation, built back to front
    last = terms[-1]
    term = "G.One{M%d()}" % last
    for m_i in reversed(range(len(terms) - 1)):
        tag = terms[m_i]
        rest_from = ms[m_i]["end"]
        o2 = b"".join(m["body"] for m in ms[m_i + 1:])
        term = "G.Many{MO%d(), MT%d(), M%d(), %s, %s, {==}}" % (tag, tag, tag, ulist(o2), term)
    f.write("def FILE%d() -> List<&2, U32>:\n  %s\n\n" % (k, ulist(data)))
    f.write("def BODY%d() -> List<&2, U32>:\n  %s\n\n" % (k, ulist(whole)))
    f.write("def F%d() -> G.Gzip<FILE%d(), BODY%d()>:\n  %s\n\n" % (k, k, k, term))
    return whole


def gzip_tool(text):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "x.txt")
        open(p, "wb").write(text)
        # gzip(1) stores the file's MTIME: a fixed one, so this file is
        # reproduced byte for byte
        os.utime(p, (1796757532, 1796757532))
        return subprocess.run(["gzip", "-c", "-9", p], check=True, capture_output=True).stdout


def tool(argv, text):
    return subprocess.run(argv, input=text, check=True, capture_output=True).stdout


def bgzip_like(text, size):
    # as bgzip (BGZF) writes: members of at most size input bytes, each
    # with an FEXTRA subfield BC (the member's size less 1), then an empty
    # member as the end-of-file marker
    out = b""
    for i in list(range(0, len(text), size)) + [len(text)]:
        part = text[i:i + size]
        z = dw.raw(part, 6)
        bsize = 10 + 2 + 6 + len(z) + 8 - 1
        ex = struct.pack("<HBBHH", 6, 66, 67, 2, bsize)
        out += bytes([31, 139, 8, 4, 0, 0, 0, 0, 0, 255]) + ex + z + struct.pack("<II", zlib.crc32(part), len(part))
    return out


def by_hand(text):
    # FHCRC, FEXTRA, FNAME and FCOMMENT all set
    flg = 2 | 4 | 8 | 16
    hdr = bytes([31, 139, 8, flg, 1, 2, 3, 4, 0, 3]) + bytes([2, 0, 0xAB, 0xCD]) + b"a.txt\0" + b"hi\0"
    c16 = struct.pack("<H", zlib.crc32(hdr) & 0xFFFF)
    z = dw.raw(text, 6)
    return hdr + c16 + z + struct.pack("<II", zlib.crc32(text), len(text))


CASES = [
    ("gzip(1), with FNAME", b"hello, hello, hello\n", gzip_tool(b"hello, hello, hello\n")),
    ("Python's gzip module, no optional fields", b"abcabcabc", gzip.compress(b"abcabcabc", mtime=0)),
    ("by hand: FHCRC, FEXTRA, FNAME and FCOMMENT", b"xyz", by_hand(b"xyz")),
    ("two members", b"ab" + b"cd", gzip.compress(b"ab", mtime=0) + gzip.compress(b"cd", mtime=0)),
    ("cat of two gzip -n outputs", b"one\n" + b"two two\n", tool(["gzip", "-n", "-c"], b"one\n") + tool(["gzip", "-n", "-c"], b"two two\n")),
    ("pigz -n, then gzip -n appended", b"pigz pigz pigz\n" + b"tail\n", tool(["pigz", "-n", "-c"], b"pigz pigz pigz\n") + tool(["gzip", "-n", "-c"], b"tail\n")),
    ("bgzip-like: BC subfields, 8-byte members, an empty last member", b"block by block, bgzf", bgzip_like(b"block by block, bgzf", 8)),
]


def main():
    out = sys.argv[1]
    with open(out, "w") as f:
        f.write("# Generated by gen_spec_witness.py: gzip files, accepted by SPEC.bend.\n")
        f.write("import Base\nimport ../SPEC.bend as G\nimport ../../deflate/SPEC.bend as D\n\n")
        for k, (what, body, data) in enumerate(CASES):
            assert gzip.decompress(data) == body, what
            f.write("# %d: %s (%d bytes)\n" % (k, what, len(data)))
            got = emit(k, data, f)
            assert got == body, what
    print("wrote", out, len(CASES), "files")


if __name__ == "__main__":
    main()
