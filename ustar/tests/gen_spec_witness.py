#!/usr/bin/env python3
# gen_spec_witness.py OUT.bend -- writes, for a few archives made by
# bsdtar, Python's tarfile and (when built; TAR_TOOL names its binary) the
# gralha tar tool, a Bend
# proof that SPEC.bend's relation accepts each, with the entries Python
# reads from it: each entry's type flag, path and data.
import io
import os
import subprocess
import sys
import tarfile
import tempfile

HERE = os.path.dirname(os.path.realpath(__file__))
TOOL = os.environ.get("TAR_TOOL") or os.path.join(HERE, "..", "..", "..", "bend2-tar-demo", "tar")


def ulist(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def octal_split(f):
    i = 0
    while i < len(f) and 48 <= f[i] <= 55:
        i += 1
    ds, ts = f[:i], f[i:]
    assert ds and ts and all(t in (0, 32) for t in ts), f
    return ds, ts


def cstr(f):
    return f[:f.index(0)] if 0 in f else f


def header_term(blk):
    sd, st = octal_split(blk[124:136])
    cd, ct = octal_split(blk[148:156])
    assert int(cd, 8) == sum(blk[:148]) + 256 + sum(blk[156:]), "checksum"
    assert blk[257:263] == b"ustar\0" and blk[263:265] == b"00"
    name, prefix = cstr(blk[0:100]), cstr(blk[345:500])
    path = prefix + b"/" + name if prefix else name
    term = "U.Header{{==}, {==}, {==}, %s, U.Octal{%s, {==}, {==}, {==}}, {==}, %s, U.Octal{%s, {==}, {==}, {==}}, {==}, {==}, {==}}" % (
        ulist(sd), ulist(st), ulist(cd), ulist(ct))
    return term, blk[156], path, int(sd, 8)


def recs_term(data):
    kvs, steps, i = [], [], 0
    while i < len(data):
        sp = data.index(32, i)
        n = int(data[i:sp])
        rec = data[i:i + n]
        assert rec[-1] == 10
        eq = rec.index(61)
        key, val = rec[sp - i + 1:eq], rec[eq + 1:-1]
        steps.append((data[i:sp], key, val, data[i + n:]))
        kvs.append((key, val))
        i += n
    term = "U.RNil{{==}, {==}}"
    for j in reversed(range(len(steps))):
        ds, key, val, rest = steps[j]
        term = "U.RCon{%s, %s, %s, %s, {==}, {==}, {==}, {==}, %s, %s, {==}}" % (
            ulist(ds), ulist(key), ulist(val), ulist(rest), kvlist(kvs[j + 1:]), term)
    return term, kvs


def kvlist(kvs):
    return "[" + ", ".join("U.Kv{%s, %s}" % (ulist(k), ulist(v)) for k, v in kvs) + "]"


def entlist(es):
    return "[" + ", ".join("U.Ent{%d, %s, %s}" % (k, ulist(p), ulist(d)) for k, p, d in es) + "]"


def tar_term(data):
    """The derivation of Tar<NoPax{}, data, es>, and es."""
    steps, i, ov = [], 0, None
    while True:
        blk = data[i:i + 512]
        if blk == bytes(512):
            rest = data[i:]
            assert rest == bytes(len(rest)) and len(rest) % 512 == 0 and len(rest) >= 1024
            assert ov is None
            steps.append(("end", len(rest) // 512))
            break
        h, kind, path, size = header_term(blk)
        body = data[i + 512:i + 512 + size]
        npad = (-size) % 512
        pad = data[i + 512 + size:i + 512 + size + npad]
        rest = data[i + 512 + size + npad:]
        if kind in (120, 103):
            assert ov is None
            rt, kvs = recs_term(body)
            steps.append(("x" if kind == 120 else "g", blk, path, size, h, body, pad, rest, kvs, rt))
            if kind == 120:
                ps = [v for k, v in kvs if k == b"path"]
                ov = ("pax", ps[-1] if ps and ps[-1] else None)
        else:
            p = path if ov is None or ov[1] is None else ov[1]
            steps.append(("entry", blk, kind, path, size, h, body, pad, rest, p))
            ov = None
        i += 512 + size + npad
    es = [(s[2], s[9], s[6]) for s in steps if s[0] == "entry"]
    term, k = None, len(es)
    for s in reversed(steps):
        if s[0] == "end":
            term = "U.End{{==}, %dn, {==}, {==}, {==}}" % s[1]
        elif s[0] == "entry":
            _, blk, kind, path, size, h, body, pad, rest, p = s
            k -= 1
            term = "U.Entry{%s, %d, %s, %dn, %s, {==}, %s, %s, %s, {==}, {==}, {==}, %s, %s, {==}}" % (
                ulist(blk), kind, ulist(path), size, h, ulist(body), ulist(pad), ulist(rest), entlist(es[k + 1:]), term)
        else:
            tag, blk, path, size, h, body, pad, rest, kvs, rt = s
            name = "PaxX" if tag == "x" else "PaxG"
            term = "U.%s{{==}, %s, %s, %dn, %s, %s, %s, %s, {==}, {==}, {==}, %s, %s, %s}" % (
                name, ulist(blk), ulist(path), size, h, ulist(body), ulist(pad), ulist(rest), kvlist(kvs), rt, term)
    return term, es


def python_entries(data):
    out = []
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        for m in t.getmembers():
            d = t.extractfile(m).read() if m.isfile() else b""
            out.append((m.name, d))
    return out


def files(d, spec):
    for name, body in spec:
        p = os.path.join(d, name)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "wb").write(body)


def bsdtar(fmt, spec):
    with tempfile.TemporaryDirectory() as d:
        files(d, spec)
        r = subprocess.run(["tar", "--format", fmt, "-b", "2", "-cf", "-"] + [n for n, _ in spec], cwd=d, check=True, capture_output=True)
        return r.stdout


def pytar(fmt, spec, dirs=(), pax_headers=None):
    tarfile.RECORDSIZE = 1024
    b = io.BytesIO()
    with tarfile.open(fileobj=b, mode="w", format=fmt, pax_headers=pax_headers or {}) as t:
        for n in dirs:
            ti = tarfile.TarInfo(n)
            ti.type = tarfile.DIRTYPE
            t.addfile(ti)
        for n, body in spec:
            ti = tarfile.TarInfo(n)
            ti.size = len(body)
            t.addfile(ti, io.BytesIO(body))
    return b.getvalue()


def tool(spec):
    with tempfile.TemporaryDirectory() as d:
        files(d, spec)
        subprocess.run([TOOL, "-cf", "out.tar"] + [n for n, _ in spec], cwd=d, check=True, capture_output=True)
        return open(os.path.join(d, "out.tar"), "rb").read()


LONG = "d/" + "n" * 110 + ".txt"
DEEP = "p" * 60 + "/" + "q" * 60 + "/f.txt"

CASES = [
    ("bsdtar, ustar", lambda: bsdtar("ustar", [("a.txt", b"alpha\n"), ("b.txt", b"")])),
    ("bsdtar, pax, a long name", lambda: bsdtar("pax", [(LONG, b"long\n")])),
    ("tarfile, ustar, a prefix and a directory", lambda: pytar(tarfile.USTAR_FORMAT, [(DEEP, b"deep")], dirs=["p" * 60])),
    ("tarfile, pax, a global header and a long name", lambda: pytar(tarfile.PAX_FORMAT, [(LONG, b"x" * 600)], pax_headers={"comment": "hi"})),
]
if os.path.exists(TOOL):
    CASES.append(("the gralha tar tool", lambda: tool([("a.txt", b"alpha\n"), ("c.bin", bytes(range(256)) * 3)])))


def main():
    out = sys.argv[1]
    with open(out, "w") as f:
        f.write("# Generated by gen_spec_witness.py: archives, accepted by SPEC.bend.\n")
        f.write("import Base\nimport ../SPEC.bend as U\n\n")
        for k, (what, make) in enumerate(CASES):
            data = make()
            term, es = tar_term(data)
            want = python_entries(data)
            got = [(p.decode(), d) for kind, p, d in es]
            assert [(n.rstrip("/"), d) for n, d in got] == want, (what, got, want)
            f.write("# %d: %s (%d bytes)\n" % (k, what, len(data)))
            f.write("def A%d() -> List<&2, U32>:\n  %s\n\n" % (k, ulist(data)))
            f.write("def E%d() -> List<&2, U.Ent>:\n  %s\n\n" % (k, entlist(es)))
            f.write("def T%d() -> U.Archive<A%d(), E%d()>:\n  U.Archive{{==}, %s}\n\n" % (k, k, k, term))
            print(k, what, len(data), "bytes,", len(es), "entries")
    print("wrote", out, len(CASES), "archives")


if __name__ == "__main__":
    main()
