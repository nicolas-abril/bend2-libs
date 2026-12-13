#!/usr/bin/env python3
# gen_bsd_witness.py OUTDIR -- writes OUTDIR/spec_bsd.bend, spec_bsd2.bend,
# ...: for entries bsdtar 3.5.3 archives (bsdtar -cf OUT @IN over archives
# Python's tarfile makes: any metadata, devices as non-root), checks by
# evaluation that SPEC.bend's bsd_head of the entry (U.BHead) is the bytes
# bsdtar wrote before the entry's data, and that hdr.bend's head of the same
# entry (Hd.Mh) is too, that tar.bend's spec_of takes the Mh to the BHead,
# and that Hd.head_len is the head's length. Numbers are kept below 2^21 (the checker computes
# them as Nats): no sizes or mtimes past 8^11, nanoseconds small.
import io
import os
import subprocess
import sys
import tarfile
import tempfile

TYPES = {tarfile.REGTYPE: 48, tarfile.LNKTYPE: 49, tarfile.SYMTYPE: 50, tarfile.CHRTYPE: 51,
         tarfile.BLKTYPE: 52, tarfile.DIRTYPE: 53, tarfile.FIFOTYPE: 54}


def ulist(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def bl(b):
    return "True{}" if b else "False{}"


# (title, path bytes, type, kw): kw mode uid gid uname gname link size mtime
# (seconds, int) ns maj min
def E(title, path, typ=tarfile.REGTYPE, **kw):
    d = dict(mode=0o644, uid=7, gid=8, uname=b"u", gname=b"g", link=b"", size=0, mtime=1000, ns=0, maj=0, min=0, magic=False)
    d.update(kw)
    return (title, path, typ, d)


GROUPS = [
    [E("a regular file", b"d/f", size=3),
     E("a directory", b"d/", tarfile.DIRTYPE, mode=0o755, mtime=2000),
     E("a hard link", b"d/h", tarfile.LNKTYPE, link=b"d/f")],
    [E("a symlink", b"d/s", tarfile.SYMTYPE, mode=0o755, link=b"f"),
     E("a FIFO", b"d/p", tarfile.FIFOTYPE),
     E("a char device", b"d/c", tarfile.CHRTYPE, maj=1, min=3)],
    [E("a long name (pax path, entry name cut)", b"d/" + b"n" * 120, size=1, mtime=5),
     E("a long symlink target (pax linkpath)", b"d/l", tarfile.SYMTYPE, link=b"t" * 110, mtime=7)],
    [E("a negative mtime (base-256, pax mtime)", b"d/f", mtime=-1, size=2),
     E("a big uid, a long uname, a block device with a big major", b"b", tarfile.BLKTYPE, uid=300000, uname=b"v" * 40, maj=300000, min=4)],
    [E("a non-ASCII path (NFD: bsdtar on macOS decomposes), nanoseconds", "d/e\u0301".encode(), ns=5, size=1, mtime=12),
     E("a path split into prefix and name", b"a" * 60 + b"/" + b"b" * 60 + b"/" + b"c" * 30, mtime=9)],
    [E("a long directory path (prefix, directories cut, '/')", b"p" * 70 + b"/" + b"q" * 90 + b"/" + b"r" * 120 + b"/", tarfile.DIRTYPE, mode=0o700),
     E("a big gid, a long gname, a hard link over 100 bytes", b"h", tarfile.LNKTYPE, gid=262144, gname=b"w" * 33, link=b"k" * 101)],
    # (the 'x' header's name differs from bsdtar's: the spec is checked
    # against the code here, and the name against bsdtar's with "./")
    [E("a directory starting with gzip's magic: the 'x' header is named ./ and bsdtar's name (our departure)", b"\x1f\x8bd/f", size=1, magic=True)],
    [E("a path that is not UTF-8 (hdrcharset=BINARY)", b"d/\xffx", size=1),
     E("a uname with a surrogate (not strict UTF-8), an overlong link", b"u", tarfile.SYMTYPE, uname=b"\xed\xa0\x80", link=b"\xc0\xaf")],
]


def make_in(group):
    b = io.BytesIO()
    with tarfile.open(fileobj=b, mode="w", format=tarfile.PAX_FORMAT) as tf:
        for title, path, typ, d in group:
            ti = tarfile.TarInfo(path.decode("utf-8", "surrogateescape"))
            ti.type = typ
            ti.mode, ti.uid, ti.gid = d["mode"], d["uid"], d["gid"]
            ti.uname, ti.gname = d["uname"].decode("utf-8", "surrogateescape"), d["gname"].decode("utf-8", "surrogateescape")
            ti.linkname = d["link"].decode("utf-8", "surrogateescape")
            ti.mtime = d["mtime"]
            ti.devmajor, ti.devminor = d["maj"], d["min"]
            ti.size = d["size"]
            if d["ns"]:
                ti.pax_headers = {"mtime": "%d.%09d" % (d["mtime"], d["ns"])}
            tf.addfile(ti, io.BytesIO(b"z" * d["size"]) if d["size"] else None)
    return b.getvalue()


def heads(data):
    """The bytes before each entry's data: [x header, records, padding] and
    the header."""
    out, i, start = [], 0, 0
    while data[i:i + 512] != bytes(512):
        h = data[i:i + 512]
        assert h[124] != 128
        size = int(h[124:136].strip(b" \0") or b"0", 8)
        if h[156] == 120:
            i += 512 + (size + 511) // 512 * 512
            continue
        out.append(data[start:i + 512])
        i += 512 + (size + 511) // 512 * 512
        start = i
    return out


def unmagic(h):
    """bsdtar's head with its 'x' header's name field "./" and the name
    (it starts with gzip's magic), the checksum redone."""
    h = bytearray(h)
    name = bytes(h[0:100]).rstrip(b"\0")
    assert name[:2] == b"\x1f\x8b" and len(name) <= 98 and h[156] == 120
    h[0:100] = (b"./" + name).ljust(100, b"\0")
    h[148:156] = b"        "
    h[148:156] = b"%06o\0 " % sum(h[0:512])
    return bytes(h)


def bstr(bs):
    return "str(%s)" % ulist(bs)


def u64(v):
    v %= 1 << 64
    return "U64.U64{%d, %d}" % (v >> 32, v & 0xffffffff)


def terms(path, typ, d):
    k = TYPES[typ]
    mt = d["mtime"]
    neg = mt < 0
    spec = "U.BHead{%s, %d, %dn, %dn, %dn, %dn, %s, %dn, %dn, %s, %s, %s, %dn, %dn}" % (
        ulist(path), k, d["mode"], d["uid"], d["gid"], d["size"], bl(neg), -mt if neg else mt, d["ns"],
        ulist(d["uname"]), ulist(d["gname"]), ulist(d["link"]), d["maj"], d["min"])
    code = "Hd.Mh{%s, %d, %d, %d, %d, %s, %s, %d, %s, %s, %s, %d, %d}" % (
        bstr(path), k, d["mode"], d["uid"], d["gid"], u64(d["size"]), u64(mt), d["ns"],
        bstr(d["uname"]), bstr(d["gname"]), bstr(d["link"]), d["maj"], d["min"])
    return spec, code


def main():
    outdir = sys.argv[1]
    tmp = tempfile.mkdtemp()
    for g, group in enumerate(GROUPS):
        inp, out = os.path.join(tmp, "in.tar"), os.path.join(tmp, "out.tar")
        open(inp, "wb").write(make_in(group))
        subprocess.run(["bsdtar", "-cf", out, "@" + inp], check=True)
        hs = heads(open(out, "rb").read())
        assert len(hs) == len(group), (len(hs), len(group))
        s = ("# Generated by gen_bsd_witness.py: bsdtar 3.5.3's bytes before an entry's\n"
             "# data are SPEC.bend's bsd_head of the entry and hdr.bend's head of it.\n"
             "import Base\nimport ../SPEC.bend as U\nimport ../hdr.bend as Hd\n"
             "import ../../byte-words/lists.bend as BL\nimport ../../u64/u64.bend as U64\nimport ../tar.bend as T\n\n"
             "def str(xs: List<&2, U32>) -> String:\n  match xs:\n    case Nil{}:\n      SNil{}\n"
             "    case x <> t:\n      SCon{Chr{x}, str(t)}\n")
        for n, ((title, path, typ, d), h) in enumerate(zip(group, hs)):
            spec, code = terms(path, typ, d)
            if d["magic"]:
                x = unmagic(h)[:100]
                s += "\n# %d: %s\n" % (n, title)
                s += "def S%d() -> {U.bsd_head(%s) == BL.str_bytes(Hd.head(%s)) : List<&2, U32>}:\n  {==}\n\n" % (n, spec, code)
                s += "def N%d() -> {List.take(&2, U32, U.bsd_head(%s), 100n) == %s : List<&2, U32>}:\n  {==}\n" % (n, spec, ulist(x))
                continue
            s += "\n# %d: %s (%d bytes)\n" % (n, title, len(h))
            s += "def B%d() -> List<&2, U32>:\n  %s\n\n" % (n, ulist(h))
            s += "def S%d() -> {U.bsd_head(%s) == B%d() : List<&2, U32>}:\n  {==}\n\n" % (n, spec, n)
            s += "def C%d() -> {BL.str_bytes(Hd.head(%s)) == B%d() : List<&2, U32>}:\n  {==}\n\n" % (n, code, n)
            if max(d["uid"], d["gid"], d["maj"], d["min"], d["size"], abs(d["mtime"])) < 1 << 16:
                # (U32.to_nat of a bigger value overflows the checker's stack)
                s += "def P%d() -> {T.spec_of(%s) == %s : U.BHead}:\n  {==}\n\n" % (n, code, spec)
            s += "def L%d() -> {U32.to_nat(Hd.head_len(%s)) == %dn : Nat}:\n  {==}\n" % (n, code, len(h))
        name = "spec_bsd.bend" if g == 0 else "spec_bsd%d.bend" % (g + 1)
        with open(os.path.join(outdir, name), "w") as fh:
            fh.write(s)
        print(name, [len(h) for h in hs])


main()
