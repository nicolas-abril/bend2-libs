#!/usr/bin/env python3
"""Run the generated TCK scenarios (Tck_*.bend) as native programs.

The Tck_*.bend files are generated (and git-ignored): run tools/tck.py first.

Each group of features becomes one Bend program: the scenarios' check defs, and
a main that runs the scenario whose index is its argument and prints its
verdict. `bend` compiles the program to C, clang to a binary, and every scenario
runs in its own process. This is the fast path; the laws checked by `bend` stay
the reference (a native binary runs the same definitions eagerly).

    python3 cypher/tools/tck_native.py                    # every feature
    python3 cypher/tools/tck_native.py Tck_009 Tck_142    # some features

Options: --group N (scenarios per program, default 250), --builds N (parallel
builds, default 1: one takes some 5.5 GB), --jobs N (parallel scenarios, default 10), --timeout S (per
scenario, default 120), --out DIR (default $TMPDIR/cypher-tck-native), --cc
PATH (default $CC, else Homebrew's LLVM clang, else cc). Apple's clang crashes
on the large generated C ("live register clobbered"); use LLVM's.

Binaries are cached under --out by a hash of their source and the cypher
modules, so a rerun after a change rebuilds only what changed. Results go to
OUT/results.txt ("label verdict seconds"); the exit status is 0 iff all pass.
"""
import argparse, concurrent.futures as cf, glob, hashlib, os, re, shutil, subprocess, sys, tempfile, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.dirname(HERE)
LAW = re.compile(r'(?m)^law (official_tck_\d+):')

def split_literal(m):
    # bend's compiler recurses through a string literal's characters, so a long
    # one overflows its stack: split it into ++-joined pieces, never inside an
    # escape sequence
    body = m.group(1)
    if len(body) <= 400:
        return m.group(0)
    parts, i = [], 0
    while i < len(body):
        j = min(i + 300, len(body))
        k, n = j, 0
        while k > i and body[k - 1] == '\\':
            n, k = n + 1, k - 1
        if n % 2:
            j += 1
        parts.append(body[i:j]); i = j
    return '(' + ' ++ '.join('"%s"' % p for p in parts) + ')'

def program(features):
    """The Bend source of one runner, and its scenario labels in index order."""
    out, scen = [], []
    for i, f in enumerate(features):
        s = open(os.path.join(SRC, f + '.bend')).read()
        names = LAW.findall(s)
        for nm in names:
            s = re.sub(r'(?ms)^law %s:\n.*?\n(?=\S)' % nm, '', s)
            s = re.sub(r'(?ms)^def %s\(\):\n  \{==\}\n' % nm, '', s)
        s = re.sub(r'\b(official_tck_\d+)', lambda m: f.lower() + '_' + m.group(1), s)
        s = re.sub(r'"((?:[^"\\\n]|\\.)*)"', split_literal, s)
        if i:
            s = re.sub(r'(?m)^(import .*|#.*)\n', '', s)
        out.append(s.rstrip('\n'))
        scen += [('%s/%s' % (f, nm), '%s_%s_check' % (f.lower(), nm)) for nm in names]
    # dispatch: a balanced tree of index comparisons, each a match, so only the
    # selected scenario is evaluated
    defs = []
    def sel(lo, hi):
        name = 'sel_%d_%d' % (lo, hi)
        if hi - lo == 1:
            label, fn = scen[lo]
            defs.append('def %s(+i: U32) -> String:\n  verdict("%s", %s(R.empty_database()))\n' % (name, label, fn))
            return name
        mid = (lo + hi) // 2
        a, b = sel(lo, mid), sel(mid, hi)
        defs.append('def %s.go(c: Bool, +i: U32) -> String:\n  match c:\n    case True{}:\n      %s(i)\n'
                    '    case False{}:\n      %s(i)\n' % (name, a, b))
        defs.append('def %s(+i: U32) -> String:\n  %s.go(U32.is_lt(i, %d), i)\n' % (name, name, mid))
        return name
    n = len(scen); top = sel(0, n)
    main = '''def verdict(+name: String, +r: R.CypherEval<Bool>) -> String:
  match r:
    case R.eval_ok{True{}}:
      name ++ " pass"
    case _:
      name ++ " FAIL"

%s
def run_in(ok: Bool, +i: U32) -> String:
  match ok:
    case True{}:
      %s(i)
    case False{}:
      "index out of range"

def run_num(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "bad index"
    case Some{+i}:
      run_in(U32.is_lt(i, %d), i)

def run_rest(args: List<&1, String>) -> String:
  match args:
    case Nil{}:
      "%d scenarios"
    case s <> _:
      run_num(U32.read(s))

def run_args(args: List<&1, String>) -> String:
  match args:
    case Nil{}:
      "no program name"
    case _ <> rest:
      run_rest(rest)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    IO.print(run_args(args))
''' % ('\n'.join(defs), top, n, n)
    return '\n\n'.join(out) + '\n\n' + main, [label for label, _ in scen]

def find_cc(given):
    if given:
        return given
    for c in [os.environ.get('CC'), '/opt/homebrew/opt/llvm/bin/clang', '/opt/homebrew/opt/llvm@22/bin/clang',
              '/usr/local/opt/llvm/bin/clang', shutil.which('clang'), shutil.which('cc')]:
        if c and os.path.exists(c):
            return c
    sys.exit('no C compiler found: pass --cc')

def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('features', nargs='*', help='Tck_NNN names (default: all)')
    ap.add_argument("--group", type=int, default=250)
    ap.add_argument('--builds', type=int, default=1)
    ap.add_argument('--jobs', type=int, default=10)
    ap.add_argument('--timeout', type=float, default=120)
    ap.add_argument('--out', default=os.path.join(tempfile.gettempdir(), 'cypher-tck-native'))
    ap.add_argument('--cc')
    a = ap.parse_args()
    cc = find_cc(a.cc); os.makedirs(a.out, exist_ok=True)
    feats = []
    for f in sorted(glob.glob(os.path.join(SRC, 'Tck_*.bend'))):
        b = os.path.basename(f)[:-5]
        if (not a.features or b in a.features) and LAW.search(open(f).read()):
            feats.append((b, len(LAW.findall(open(f).read()))))
    groups, cur, cnt = [], [], 0
    for b, n in feats:
        cur.append(b); cnt += n
        if cnt >= a.group:
            groups.append(cur); cur, cnt = [], 0
    if cur:
        groups.append(cur)
    # the generated programs import the cypher modules from their own directory
    work = os.path.join(a.out, 'src'); os.makedirs(work, exist_ok=True)
    modules = hashlib.sha256()
    for f in sorted(glob.glob(os.path.join(SRC, '*.bend'))):
        if not os.path.basename(f).startswith('Tck_'):
            data = open(f, 'rb').read(); modules.update(data)
            dst = os.path.join(work, os.path.basename(f))
            if not os.path.exists(dst) or open(dst, 'rb').read() != data:
                open(dst, 'wb').write(data)
    print('%d scenarios in %d features, %d programs (cc: %s)' % (sum(n for _, n in feats), len(feats), len(groups), cc), flush=True)

    def build(i):
        text, labels = program(groups[i])
        key = hashlib.sha256(modules.digest() + text.encode() + cc.encode()).hexdigest()[:16]
        exe = os.path.join(a.out, 'run-%s' % key)
        if os.path.exists(exe):
            return i, exe, labels, 0, 'cached'
        t0 = time.time(); bend = os.path.join(work, 'G%d.bend' % i); c = exe + '.c'
        open(bend, 'w').write(text)
        r = subprocess.run(['bend', bend, '-o', c], cwd=work, capture_output=True, text=True)
        if r.returncode == 0 and os.path.exists(c):
            r = subprocess.run([cc, '-O2', '-w', c, '-o', exe + '.tmp', '-lm', '-lpthread'], capture_output=True, text=True)
            if r.returncode == 0:
                os.replace(exe + '.tmp', exe)
        if os.path.exists(c):
            os.remove(c)
        ok = os.path.exists(exe)
        return i, exe if ok else None, labels, time.time() - t0, '' if ok else (r.stdout + r.stderr)[-600:]

    t0 = time.time(); jobs = []; failed = []
    with cf.ThreadPoolExecutor(a.builds) as ex:
        for i, exe, labels, t, msg in ex.map(build, range(len(groups))):
            print('program %d/%d: %s' % (i + 1, len(groups), 'cached' if msg == 'cached' else
                  ('built in %ds' % t if exe else 'BUILD FAILED\n' + msg)), flush=True)
            if exe:
                jobs += [(exe, j, lab) for j, lab in enumerate(labels)]
            else:
                failed += labels
    print('builds: %ds' % (time.time() - t0), flush=True)

    def run(job):
        exe, j, lab = job; t = time.time()
        try:
            r = subprocess.run([exe, str(j)], capture_output=True, text=True, timeout=a.timeout)
            last = (r.stdout + r.stderr).strip().split('\n')[-1]
            v = 'pass' if last == lab + ' pass' else ('FAIL' if last == lab + ' FAIL' else 'crash')
        except subprocess.TimeoutExpired:
            v = 'timeout'
        return lab, v, time.time() - t

    t0 = time.time()
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        res = sorted(ex.map(run, jobs)) + [(lab, 'unbuilt', 0.0) for lab in failed]
    open(os.path.join(a.out, 'results.txt'), 'w').write(''.join('%s %s %.2f\n' % r for r in res))
    bad = [r for r in res if r[1] != 'pass']
    for lab, v, t in bad:
        print('%s %s' % (lab, v))
    print('runs: %ds; %s' % (time.time() - t0, dict(Counter(v for _, v, _ in res))))
    print('pass %d of %d; results in %s' % (len(res) - len(bad), len(res), os.path.join(a.out, 'results.txt')))
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
