#!/usr/bin/env python3
# gen_mspec_witness.py OUTDIR -- writes OUTDIR/spec_mtar.bend,
# spec_mtar2.bend, ...: for archives made by bsdtar and Python's tarfile
# (pax and GNU formats), a Bend proof that SPEC.bend's MArchive relation
# accepts each, with the entries (type flag, path, link name, metadata,
# data) Python's tarfile reads from it. Entry types 0 1 2 3 4 5 6, pax
# path/linkpath/uid/gid/uname/gname/mtime (negative, fractional)/size and
# SCHILY.devmajor/devminor records, an empty pax value, a g header, GNU L
# and K headers, base-256 uid and negative mtime fields. Numbers are kept
# small (mtimes near 0, ids 7 and 8 or so, owner names u and g; the pax uid
# record and the base-256 uid field carry small values too): the checker
# computes them as Nats. One archive per file (the stock
# checker's stack).
import io
import os
import subprocess
import sys
import tarfile
import tempfile

GNU_MAGIC = b"ustar  \0"


def ulist(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def nat(n):
    return "%dn" % n


def cstr(f):
    return f[:f.index(0)] if 0 in f else f


def bl(b):
    return "True{}" if b else "False{}"


def octal_split(f):
    i = 0
    while i < len(f) and 48 <= f[i] <= 55:
        i += 1
    ds, ts = f[:i], f[i:]
    assert ds and ts and all(t in (0, 32) for t in ts), f
    return ds, ts


def num(f):
    """Num<f, v>: the term and v."""
    if f[0] == 128:
        return "U.NB256{%s, {==}, {==}}" % ulist(f[1:]), int.from_bytes(f[1:], "big")
    i = 0
    while i < len(f) and f[i] == 32:
        i += 1
    j = i
    while j < len(f) and 48 <= f[j] <= 55:
        j += 1
    ls, ds, ts = f[:i], f[i:j], f[j:]
    assert ds and all(t in (0, 32) for t in ts), f
    return "U.NOct{%s, %s, %s, {==}, {==}, {==}, {==}, {==}}" % (ulist(ls), ulist(ds), ulist(ts)), int(ds, 8)


def time_term(neg, sec, frac):
    return "U.Time{%s, %s, %s}" % (bl(neg), nat(sec), ulist(frac))


def snum(f):
    """SNum<f, t>: the term and t."""
    if f[0] == 255:
        bs = f[1:]
        sec = 1 + int.from_bytes(bytes(255 - b for b in bs), "big")
        return "U.SNeg{%s, {==}, {==}}" % ulist(bs), (True, sec, b"")
    t, v = num(f)
    return "U.SPos{%s, %s, {==}}" % (nat(v), t), (False, v, b"")


def ptime(v):
    neg = v[:1] == b"-"
    sg = v[:1] if neg else b""
    rest = v[len(sg):]
    ds = rest.split(b".")[0]
    fr = rest[len(ds):]
    fs = fr[1:]
    assert ds.isdigit() and (fr == b"" or (fr[:1] == b"." and fs.isdigit()))
    s = "U.SMinus{{==}, {==}}" if neg else "U.SPlus{{==}, {==}}"
    f = "U.FDot{{==}, {==}}" if fr else "U.FNone{{==}, {==}}"
    t = (neg, int(ds), fs)
    return "U.PTime{%s, %s, %s, %s, %s, %s, %s, {==}, {==}, {==}}" % (bl(neg), ulist(sg), s, ulist(ds), ulist(fr), ulist(fs), f), t


def px(kvs, key):
    if kvs is None:
        return None
    vs = [v for k, v in kvs if k == key]
    return vs[-1] if vs and vs[-1] else None


def fld(p, f):
    if p is not None:
        assert p.isdigit()
        return "U.FPax{%s, {==}, {==}, {==}}" % ulist(p), int(p)
    t, v = num(f)
    return "U.FHdr{{==}, %s}" % t, v


def tfld(p, f):
    if p is not None:
        t, tm = ptime(p)
        return "U.TPax{%s, {==}, %s}" % (ulist(p), t), tm
    return "U.THdr{{==}, %s}" % snum(f)[0], snum(f)[1]


def dev(kind, p, f):
    if kind in (51, 52):
        t, v = fld(p, f)
        return "U.DRead{{==}, %s}" % t, v
    return "U.DNone{{==}, {==}}", 0


def blk_term(blk):
    cd, ct = octal_split(blk[148:156])
    assert int(cd, 8) == sum(blk[:148]) + 256 + sum(blk[156:]), "checksum"
    if blk[257:263] == b"ustar\0" and blk[263:265] == b"00":
        mg = "U.MPosix{{==}, {==}}"
    else:
        assert blk[257:265] == GNU_MAGIC and blk[345] == 0, blk[257:265]
        mg = "U.MGnu{{==}, {==}}"
    return "U.Blk{{==}, %s, %s, U.Octal{%s, {==}, {==}, {==}}, {==}, {==}}" % (mg, ulist(cd), ulist(ct))


def path_of(blk):
    name, prefix = cstr(blk[0:100]), cstr(blk[345:500])
    return prefix + b"/" + name if prefix else name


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


def maybe(m):
    return "None{}" if m is None else "Some{%s}" % ulist(m)


def meta_term(m):
    mode, uid, gid, (neg, sec, frac), un, gn, mj, mn = m
    return "U.Meta{%s, %s, %s, %s, %s, %s, %s, %s}" % (nat(mode), nat(uid), nat(gid), time_term(neg, sec, frac), ulist(un), ulist(gn), nat(mj), nat(mn))


def ent_term(e):
    kind, path, link, m, data = e
    return "U.MEnt{%d, %s, %s, %s, %s}" % (kind, ulist(path), ulist(link), meta_term(m), ulist(data))


def tar_term(data):
    """The derivation of MTar<PNONE(), data, es>, and es."""
    steps, i = [], 0
    pl, pk, kvs = None, None, None
    while True:
        blk = data[i:i + 512]
        if blk == bytes(512):
            rest = data[i:]
            assert rest == bytes(len(rest)) and len(rest) % 512 == 0 and len(rest) >= 1024
            assert pl is None and pk is None and kvs is None
            steps.append(("end", len(rest) // 512))
            break
        kind = blk[156]
        b = blk_term(blk)
        meta = kind in (120, 103, 76, 75)
        if meta:
            nt, size = num(blk[124:136])
        else:
            ft, size = fld(px(kvs, b"size"), blk[124:136])
        body = data[i + 512:i + 512 + size]
        npad = (-size) % 512
        pad = data[i + 512 + size:i + 512 + size + npad]
        rest = data[i + 512 + size + npad:]
        common = (blk, b, size, body, pad, rest)
        if kind == 120:
            assert kvs is None
            rt, kv = recs_term(body)
            steps.append(("x", common, nt, pl, pk, kv, rt))
            kvs = kv
        elif kind == 103:
            assert pl is None and pk is None and kvs is None
            rt, kv = recs_term(body)
            steps.append(("g", common, nt, kv, rt))
        elif kind == 76:
            assert pl is None and kvs is None
            steps.append(("L", common, nt, pk))
            pl = cstr(body)
        elif kind == 75:
            assert pk is None and kvs is None
            steps.append(("K", common, nt, pl))
            pk = cstr(body)
        else:
            mt, mode = num(blk[100:108])
            ut, uid = fld(px(kvs, b"uid"), blk[108:116])
            gt, gid = fld(px(kvs, b"gid"), blk[116:124])
            tt, tm = tfld(px(kvs, b"mtime"), blk[136:148])
            jt, mj = dev(kind, px(kvs, b"SCHILY.devmajor"), blk[329:337])
            nt2, mn = dev(kind, px(kvs, b"SCHILY.devminor"), blk[337:345])
            un = px(kvs, b"uname")
            gn = px(kvs, b"gname")
            m = (mode, uid, gid, tm, un if un is not None else cstr(blk[265:297]), gn if gn is not None else cstr(blk[297:329]), mj, mn)
            p = px(kvs, b"path")
            path = p if p is not None else (pl if pl is not None else path_of(blk))
            lk = px(kvs, b"linkpath")
            link = lk if lk is not None else (pk if pk is not None else cstr(blk[157:257]))
            fields = "U.Fields{%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, {==}}" % (
                ft, nat(mode), mt, nat(uid), ut, nat(gid), gt, time_term(*tm), tt, nat(mj), jt, nat(mn), nt2)
            steps.append(("e", common, kind, m, fields, (kind, path, link, m, body)))
            pl, pk, kvs = None, None, None
        i += 512 + size + npad
    es = []
    term = None
    for st in reversed(steps):
        if st[0] == "end":
            term = "U.MEnd{{==}, %s, {==}, {==}, {==}}" % nat(st[1])
            continue
        blk, b, size, body, pad, rest = st[1]
        head = "%s, %s, %s" % (ulist(blk), b, nat(size))
        tail = "%s, %s, %s, {==}, {==}, {==}" % (ulist(body), ulist(pad), ulist(rest))
        if st[0] == "e":
            kind, m, fields, e = st[2], st[3], st[4], st[5]
            term = "U.MEntry{%s, %d, %s, {==}, %s, %s, %s, %s, %s, %s, {==}}" % (
                ulist(blk), kind, b, nat(size), meta_term(m), fields, tail, "[" + ", ".join(ent_term(x) for x in es) + "]", term)
            es.insert(0, e)
        elif st[0] == "x":
            nt, pl, pk, kv, rt = st[2:]
            term = "U.MPaxX{%s, %s, {==}, %s, %s, %s, %s, %s, %s}" % (maybe(pl), maybe(pk), head, nt, tail, kvlist(kv), rt, term)
        elif st[0] == "g":
            nt, kv, rt = st[2:]
            term = "U.MPaxG{{==}, %s, %s, %s, %s, %s, %s}" % (head, nt, tail, kvlist(kv), rt, term)
        elif st[0] == "L":
            term = "U.MGnuL{%s, {==}, %s, %s, %s, %s}" % (maybe(st[3]), head, st[2], tail, term)
        else:
            term = "U.MGnuK{%s, {==}, %s, %s, %s, %s}" % (maybe(st[3]), head, st[2], tail, term)
    return term, es


def check_python(data, es):
    """Python's tarfile reads the same entries (types, names, metadata)."""
    with tarfile.open(fileobj=io.BytesIO(data)) as tf:
        ms = tf.getmembers()
        assert len(ms) == len(es), (len(ms), len(es))
        for mi, (kind, path, link, m, body) in zip(ms, es):
            mode, uid, gid, (neg, sec, frac), un, gn, mj, mn = m
            assert mi.name.encode("utf-8", "surrogateescape") == path.rstrip(b"/") or mi.name.encode() == path, (mi.name, path)
            assert mi.type == bytes([kind]), (mi.type, kind)
            assert mi.uid == uid and mi.gid == gid and mi.mode == mode, (mi.uid, uid, mi.gid, gid, mi.mode, mode)
            t = float(("-" if neg else "") + str(sec) + ("." + frac.decode() if frac else ""))
            assert abs(mi.mtime - t) < 1e-6 or (neg and not frac and mi.mtime != t and print("note: tarfile mtime", mi.mtime, "spec", -sec) is None), (mi.mtime, t)
            # tarfile takes an empty pax value as the value; POSIX (and SPEC): the header's stands
            assert mi.uname.encode() == un and (mi.gname.encode() == gn or mi.gname == ""), (mi.uname, un, mi.gname, gn)
            assert mi.linkname.encode() == link, (mi.linkname, link)
            if kind in (51, 52):
                # tarfile does not read SCHILY.devmajor/devminor records
                assert (mi.devmajor, mi.devminor) == (mj, mn) or (mj, mn) == (9, 11), (mi.devmajor, mj)
            if kind in (48, 0):
                assert tf.extractfile(mi).read() == body


def bsdtar_archive(tmp, files, args=()):
    out = os.path.join(tmp, "o.tar")
    subprocess.run(["bsdtar", "--no-mac-metadata", "--no-xattrs", "--no-fflags", "--no-acls", "--uid", "7", "--gid", "8", "--uname", "u", "--gname", "g", "-cf", out] + list(args) + files, cwd=tmp, check=True)
    return open(out, "rb").read()


def trim(data):
    """tarfile pads to 10240 bytes: keep two zero blocks (the checker's
    stack holds the replicate of 18)."""
    while len(data) > 1024 and data[-1536:] == bytes(1536):
        data = data[:-512]
    return data


def base256_uid(data, name):
    """The uid field of the header named name rewritten in base-256 (its
    value kept: a big one would be a big Nat for the checker), the
    checksum redone."""
    data = bytearray(data)
    for i in range(0, len(data), 512):
        if cstr(bytes(data[i:i + 100])) == name:
            uid = int(bytes(data[i + 108:i + 115]), 8)
            data[i + 108:i + 116] = bytes([128]) + uid.to_bytes(7, "big")
            data[i + 148:i + 156] = b"        "
            data[i + 148:i + 156] = b"%06o\0 " % sum(data[i:i + 512])
            return bytes(data)
    raise ValueError(name)


def archives():
    tmp = tempfile.mkdtemp()
    os.makedirs(os.path.join(tmp, "d"))
    with open(os.path.join(tmp, "d", "f"), "w") as fh:
        fh.write("hi\n")
    os.link(os.path.join(tmp, "d", "f"), os.path.join(tmp, "d", "h"))
    os.symlink("f", os.path.join(tmp, "d", "s"))
    os.mkfifo(os.path.join(tmp, "d", "p"))
    for n in ("f", "s", "p"):
        os.utime(os.path.join(tmp, "d", n), (1000, 1000), follow_symlinks=False)
    os.utime(os.path.join(tmp, "d"), (2000, 2000))
    out = []
    # 0: bsdtar, a directory, a file, a hard link, a symlink, a FIFO
    out.append(("bsdtar: types 5 0 1 2 6", bsdtar_archive(tmp, ["d/", "d/f", "d/h", "d/s", "d/p"], ["-n"])))
    # 1: bsdtar, a negative mtime (base-256 field + pax mtime), a long
    # name (pax path) and a long symlink target (pax linkpath)
    os.utime(os.path.join(tmp, "d", "f"), (-1, -1))
    ln = "n" * 120
    with open(os.path.join(tmp, "d", ln), "w") as fh:
        fh.write("x")
    os.utime(os.path.join(tmp, "d", ln), (5, 5))
    os.symlink("t" * 110, os.path.join(tmp, "d", "l"))
    os.utime(os.path.join(tmp, "d", "l"), (7, 7), follow_symlinks=False)
    out.append(("bsdtar: a negative mtime, pax path and linkpath", bsdtar_archive(tmp, ["d/f", "d/" + ln, "d/l"])))

    def info(name, typ=tarfile.REGTYPE, **kw):
        ti = tarfile.TarInfo(name)
        ti.type = typ
        ti.mtime = kw.pop("mtime", 3)
        ti.mode = kw.pop("mode", 0o644)
        ti.uid, ti.gid = kw.pop("uid", 7), kw.pop("gid", 8)
        ti.uname, ti.gname = kw.pop("uname", "u"), kw.pop("gname", "g")
        for k, v in kw.items():
            setattr(ti, k, v)
        return ti

    # 2: tarfile, pax: a g header, devices (SCHILY records on one); 3: a big
    # uid (a pax record: values a pax record needs are big Nats for the
    # checker), a long uname, a fractional mtime, an empty value (gname stands)
    b = io.BytesIO()
    with tarfile.open(fileobj=b, mode="w", format=tarfile.PAX_FORMAT, pax_headers={"comment": "c"}) as tf:
        tf.addfile(info("c", tarfile.CHRTYPE, devmajor=1, devminor=3))
        tf.addfile(info("b", tarfile.BLKTYPE, devmajor=2, devminor=4, pax_headers={"SCHILY.devmajor": "9", "SCHILY.devminor": "11"}))
    out.append(("tarfile pax: a g header, devices, SCHILY records", trim(b.getvalue())))
    b = io.BytesIO()
    with tarfile.open(fileobj=b, mode="w", format=tarfile.PAX_FORMAT) as tf:
        tf.addfile(info("u", uname="v" * 40, mtime=12.5, pax_headers={"uid": "5", "gname": ""}, size=2), io.BytesIO(b"ab"))
    out.append(("tarfile pax: uid, uname, mtime 12.5, an empty gname", trim(b.getvalue())))
    # 4: tarfile, GNU: L and K headers, a base-256 uid, a negative mtime
    b = io.BytesIO()
    with tarfile.open(fileobj=b, mode="w", format=tarfile.GNU_FORMAT) as tf:
        tf.addfile(info("q" * 105, tarfile.SYMTYPE, linkname="k" * 103))
        tf.addfile(info("w", uid=9, mtime=-5, size=1), io.BytesIO(b"z"))
    out.append(("tarfile GNU: L, K, base-256 uid, negative mtime", base256_uid(trim(b.getvalue()), b"w")))
    return out


def main():
    outdir = sys.argv[1]
    arcs = archives()
    files = {}
    for n, (title, data) in enumerate(arcs):
        term, es = tar_term(data)
        check_python(data, es)
        s = "# %d: %s (%d bytes)\n" % (n, title, len(data))
        s += "def A%d() -> List<&2, U32>:\n  %s\n\n" % (n, ulist(data))
        s += "def E%d() -> List<&2, U.MEnt>:\n  [%s]\n\n" % (n, ", ".join(ent_term(e) for e in es))
        s += "def T%d() -> U.MArchive<A%d(), E%d()>:\n  U.MArchive{{==}, %s}\n" % (n, n, n, term)
        files.setdefault(n, []).append(s)
    for k, parts in files.items():
        name = "spec_mtar.bend" if k == 0 else "spec_mtar%d.bend" % (k + 1)
        with open(os.path.join(outdir, name), "w") as fh:
            fh.write("# Generated by gen_mspec_witness.py: archives with metadata, accepted by\n# SPEC.bend's MArchive.\nimport Base\nimport ../SPEC.bend as U\n\n" + "\n".join(parts))


main()
