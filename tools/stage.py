#!/usr/bin/env python3
# tools/stage.py OUT SRC:DIR... -- copies each package dir into OUT/<dir>
# and rewrites every import that leaves the package (a relative import
# into another bend2-libs dir, from this repo or a sibling repo as
# ../bend2-libs/<dir>/...) into its BendHub name, gralha-<dir>@<version>,
# from tools/versions.txt. Imports inside the package stay relative. The
# repos keep relative imports (the cluster checks and local work need
# them); publish.sh publishes the staged copies.
import os
import re
import shutil
import sys

LIBS = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
IMPORT = re.compile(r'^(import\s+)(\.\.?/\S+\.bend)(\s+as\s+\S+\s*)$', re.M)


# BendHub reserves names under 12 characters for auctions.
HUB_NAMES = {"u64": "uint64"}


def versions():
    v = {}
    for line in open(os.path.join(LIBS, "tools", "versions.txt")):
        line = line.split("#")[0].strip()
        if line:
            d, ver = line.split()
            v[d] = ver
    return v


def stage(out, src, name, vers):
    src = os.path.realpath(src)
    dst = os.path.join(out, name)
    shutil.rmtree(dst, ignore_errors=True)
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns(".git", "bench", "tar", "tar-c", "*.bin", "*.tgz"))
    for root, _, files in os.walk(dst):
        for f in files:
            if not f.endswith(".bend"):
                continue
            p = os.path.join(root, f)
            here = os.path.join(src, os.path.relpath(root, dst))
            text = open(p).read()

            def fix(m):
                tgt = os.path.normpath(os.path.join(here, m.group(2)))
                if tgt.startswith(src + os.sep):
                    return m.group(0)
                rel = os.path.relpath(tgt, LIBS)
                lib, _, rest = rel.partition(os.sep)
                if rel.startswith("..") or lib not in vers:
                    sys.exit("stage: %s imports %s, outside bend2-libs' versioned packages" % (p, m.group(2)))
                return m.group(1) + "gralha-%s@%s/%s" % (HUB_NAMES.get(lib, lib), vers[lib], rest) + m.group(3)

            new = IMPORT.sub(fix, text)
            if new != text:
                open(p, "w").write(new)
    print("staged", name, "->", dst)


if __name__ == "__main__":
    out = sys.argv[1]
    vers = versions()
    for arg in sys.argv[2:]:
        src, _, name = arg.partition(":")
        stage(out, src, name, vers)
