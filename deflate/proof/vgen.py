# Views past the input array (xsd 16, soundness S5): a lemma on the slow
# reader's view rview(rs, E, r) needs E only to keep the reader's U32
# position from wrapping (the array is read only below n < Bd(d)), so its
# bound on E (and on positions) may be Bd(dE) for any dE with 2 + dE < 32
# instead of Bd(d). generalize(text, names, fix) turns each named def
# NAME(.., +h2, .., +hEd: E < Bd(d), ..) into
#   NAMEg(.., +dE, +hdE: 2 + dE < 32, .., +hEd: E < Bd(dE), ..)  (its body
#     passed through fix: std_fix renames the calls to general lemmas and
#     passes dE, hdE where the position bound goes)
#   NAME(old parameters) = NAMEg(.., d, h2, ..)  (every old statement stays)
# Generators pass their output through it; hand files were converted once.
import re
H2 = '+h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}'
H2R = re.compile(r'^\+(\w+): \{Nat\.is_lt\(2n\+d, 32n\) == True\{\} : Bool\}$')

def h2of(ps):
    for p in ps:
        m = H2R.match(p)
        if m:
            return m.group(1)
    return None
GE = '+dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}'

def split_params(s):
    out = []; depth = 0; cur = ''
    for ch in s:
        if ch in '({<[': depth += 1
        if ch in ')}>]': depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur.strip()); cur = ''
        else:
            cur += ch
    if cur.strip(): out.append(cur.strip())
    return out

def getdef(s, name):
    i = 0 if s.startswith('def %s(' % name) else s.index('\ndef %s(' % name) + 1
    lines = s[i:].split('\n')
    k = 1
    while k < len(lines) and (lines[k].startswith(' ') or lines[k] == ''):
        k += 1
    while lines[k - 1] == '':
        k -= 1
    txt = '\n'.join(lines[:k])
    return i, i + len(txt), txt

def hdr_parts(hdr):
    m = re.match(r'def ([A-Za-z0-9_.]+)\(', hdr)
    rest = hdr[m.end():]
    depth = 1; j = 0
    while depth:
        if rest[j] == '(': depth += 1
        elif rest[j] == ')': depth -= 1
        j += 1
    return m.group(1), split_params(rest[:j - 1]), rest[j:]

BOUND = re.compile(r'^(\+\w+: \{Nat\.is_lt\((?!Pk\.lenn\(rs\)).*, )Lk\.Bd\(d\)(\) == True\{\} : Bool\})$')

def gen_params(ps):
    out = []
    for p in ps:
        if H2R.match(p):
            out += GE.split(', +')[0:1] + ['+' + GE.split(', +')[1]]
        else:
            m = BOUND.match(p)
            out.append(m.group(1) + 'Lk.Bd(dE)' + m.group(2) if m else p)
    return out

def pname(p):
    return re.match(r'[+-]?(\w+)\s*:', p).group(1)

def generalize(s, names, body_fix, suffix='g', h2name='h2'):
    """names: defs to generalize (in this text); body_fix(body) rewrites a
    general body. Returns the new text."""
    for name in names:
        i, j, t = getdef(s, name)
        hdr, body = t.split('\n', 1)
        nm, ps, tail = hdr_parts(hdr)
        h2 = h2of(ps)
        assert h2, name
        gps = gen_params(ps)
        g = 'def %s%s(%s)%s' % (name, suffix, ', '.join(gps), tail)
        args = []
        for p in ps:
            x = pname(p)
            args += ['d', h2] if x == h2 else [x]
        wrap = hdr + '\n  %s%s(%s)' % (name, suffix, ', '.join(args))
        s = s[:i] + g + '\n' + body_fix(body, h2) + '\n\n' + wrap + s[j:]
    return s

def std_fix(renames):
    """renames: call prefixes NAME( -> NAMEg( (with module alias), whose
    args d, hd, h2 / d, h2 become d, hd, dE, hdE / dE, hdE."""
    def f(b, h2='h2'):
        for a, c in renames:
            b = re.sub(r'(?<![A-Za-z0-9_.])' + re.escape(a) + r'\(', c + '(', b)
        b = re.sub(r'\bd, (hdd|hd), %s,' % h2, r'd, \1, dE, hdE,', b)
        b = re.sub(r'\(d, %s,' % h2, '(dE, hdE,', b)
        b = re.sub(r'Lk\.Bd\(d\)', 'Lk.Bd(dE)', b)
        return b
    return f

HL = '+hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}'

def targets(s, also=()):
    """the defs with h2, the array bound hl and a bound on E or a position"""
    out = []
    for m in re.finditer(r'^def ([A-Za-z0-9_.]+)\(', s, re.M):
        nm = m.group(1)
        hdr = s[m.start():s.index('\n', m.start())]
        _, ps, _ = hdr_parts(hdr)
        if h2of(ps) and (HL in ps or nm in also) and any(BOUND.match(p) for p in ps):
            out.append(nm)
    return out

# the reader's, hdcd's and hrich's general lemmas, as imported
RD = [('Rd.%s' % n, 'Rd.%sg' % n) for n in ['rdx.ok', 'rd.ok', 'ready.ok', 'readyx.ok', 'bits.ok', 'bitsx.ok']]
HC = [('Hc.HD.view', 'Hc.HD.viewg'), ('Hc.HD.bits', 'Hc.HD.bitsg'), ('Hc.HD.cnt', 'Hc.HD.cntg'), ('Hc.HD', 'Hc.HDg'), ('Hr.RHD', 'Hr.RHDg')]

def run(s, names, imported=()):
    """generalize names, their bodies calling the general lemmas of this
    file (names) and of imported files (pairs alias.NAME, alias.NAMEg)"""
    ren = [(n, n + 'g') for n in names] + list(imported)
    fix = std_fix(ren)
    def f(b, h2):
        return fix(b, h2).replace('RM.b(d, ', 'RM.b(dE, ').replace('(d, rs, E, hEd,', '(dE, rs, E, hEd,')
    return generalize(s, names, f)

def file_targets(path, alias):
    """the general lemmas of a converted file, as alias.NAME pairs"""
    s = open(path).read()
    return [('%s.%s' % (alias, n[:-1]), '%s.%s' % (alias, n)) for n in re.findall(r'^def ([A-Za-z0-9_.]+)\(', s, re.M)
            if n.endswith('g') and ('\ndef %s(' % n[:-1]) in s and '+dE: Nat' in s[s.index('\ndef %s(' % n):].split('\n', 2)[1]]
