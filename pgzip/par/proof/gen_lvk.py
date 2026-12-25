# Generates lvk.bend: python3 gen_lvk.py > lvk.bend (run from anywhere).
# Reads the programs: for each function f listed in DO it writes f.v, which
# runs f once (lbad's VP) and shows that the array f's result holds is the
# one its input held.
import os, re
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..')
MODS = {'D': 'deflate/deflate.bend', 'Fa': 'deflate/fast.bend', 'W': 'deflate/window.bend', 'Ln': 'pgzip/par/lane.bend', 'P': 'pgzip/par/seg.bend', 'SG': 'pgzip/seg.bend',
        'F': 'pgzip/par/find.bend', 'C': 'pgzip/par/chain.bend', 'Rr': 'gzip-frame/reader.bend', 'Gz': 'gzip-frame/gzip.bend', 'Gzh': 'gzip-frame/head.bend', 'Words': 'byte-words/words.bend',
        'Ml': 'pgzip/par/mark.bend', 'Rw': 'pgzip/par/resw.bend', 'Crc32': 'crc32/crc32.bend'}
AR, PU, PB, BU, BA, BB = 'Array<U32>', 'Array<U32> & U32', 'Array<U32> & Bool', 'D.Br & U32', 'D.Br & Array<U32>', 'D.Br & Bool'
# type: projection, which field holds the array
PROJ = {PU: ('Wg.rA', 0), PB: ('Wg.mA', 0), 'D.Br': ('Wg.bA', 0), BU: ('Wg.pA', 0), BA: ('Wg.qA', 0), 'D.Hd': ('Wg.hA', 0), 'D.Dy': ('Wg.yA', 0), 'D.Dl': ('Wg.lA', 0),
        BB: ('jA', 0), 'D.Inf': ('nA', 0), 'D.Cd': ('dA', 0), 'Fa.Rf': ('fA', 0), 'Fa.Fl': ('lA', 0), 'W.Wz': ('wA', 0), 'Rr.Rd': ('rA', 0), 'C.Gw': ('gA', 0), 'C.Ge': ('eA', 0),
        'Array<U32> & C.Xs': ('uA', 0), 'Fa.Fz': ('', 0), 'Fa.Fe': ('', 0), 'F.Fd': ('kA', 0), 'F.Pr': ('pA', 0), 'F.Sc': ('cA', 0), 'F.Hd': ('hA', 0)}
DO = [('Fa', 'rf_got refill'), ('Fa', 'fz_copied'), ('Ln', 'fz_dist fz_dent fz_dref fz_len fz_sym fz_look fz_ref !loop sl_copied dist_fin dist_sym len_fin sym_run sym_step code_step !stop fl_in fl_try fl_inf fl_run fl_loop codes'),
      ('P', 'st_put st_byte st_copy st_word st_word_at st_words'),
      ('W', 'avail bad wh_go wh_nlen wh_left wh_stored wd_kk wd_kl wd_dist wd_tables wd_endc wd_end wd_clk wd_cl wd_body wd_hclen wd_hdist wd_nlit wd_hlit wh_run wh_type wh_head wc_of ws_of sl_head sl_keep sl_hd sl_last'),
      ('P', 'wc_run sl_huf ws_run sl_sto'), ('SG', 'at_stop seg_pre st_go start_at'), ('P', 'seg'),
      ('Rr', 'at_byte hd_scan hd_hc hd_ok hd_fits hd_magic hd_at st_hdr'), ('F', 'b32_hi b32_lo bits32'),
      ('C', 'sl_put gr_go gr_go0 gr_bits mb_no mb_ok mb_rd mb_size mb_crc gr_at gr_of seg_gr unview'),
      ('F', 'pr_of pre_go pre_w pre_k pre_ok !ctend ct_dst ct_lit ct_lens ct_body ct_hclen ct_hdist ct_hlit ct_hd ct_at codes_ok sc_full sc_ok sc_pre sc_w2 sc_w1 sc_word sc_cand sc_step sc_loop sc_fin hd_ok hd_fit hd_body hd_magic hd_try hd_step hd_loop hd_fin hd_first with_hd find')]
# gzwg's (and how it names them)
GQ = {'Words.byte_at': ('byte', PU), 'Words.le32_at': ('le32', PU), 'Gzh.magic_at': ('magic_at', PB), 'Gzh.gz_body_at': ('gz_body_at', PU), 'Gzh.hcrc_at': ('hcrc_at', PB)}
for f, t in (('br_bits', BU), ('br_bitsx', BU), ('br_align', 'D.Br'), ('huf_rdec', 'D.Hd'), ('cl_lens', 'D.Dy'), ('rl_loop', 'D.Dl'), ('rl_loopc', 'D.Dl'), ('dy_lens', BA)): GQ['D.' + f] = (f, t)

def split(s):
    out, dep, cur = [], 0, ''
    for i, ch in enumerate(s):
        if ch in '({[' or (ch == '<' and s[i-1] != ' ' and s[i-1] != '<'): dep += 1
        elif ch in ')}]' or (ch == '>' and s[i-1] not in '-= >' and s[i+1:i+2] != '>'): dep -= 1
        if ch == ',' and dep == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    return out + ([cur.strip()] if cur.strip() else [])

src, defs, ctor, alias, qual = {}, {}, {}, {}, {}
for m, p in MODS.items():
    src[m] = re.sub(r'(?m)^\s*#.*\n', '', open(os.path.join(root, p)).read())
    d = os.path.dirname(os.path.join(root, p)); alias[m] = {}
    for q, a in re.findall(r'(?m)^import (\S+) as (\w+)', src[m]):
        for k, v in MODS.items():
            if os.path.normpath(os.path.join(d, q)) == os.path.normpath(os.path.join(root, v)): alias[m][a] = k
    qual[m] = set(re.findall(r'(?m)^def ([\w.]+)\(', src[m])) | set(re.findall(r'(?m)^type (\w+)', src[m])) | set(re.findall(r'(?m)^  ([A-Z]\w*)\{', src[m]))
def Q(m, s):
    def f(x):
        w = x[0]
        if '.' in w and w.split('.')[0] in alias[m]: return alias[m][w.split('.')[0]] + w[w.index('.'):]
        if w in qual[m] and (w[0].isupper() or s[x.end():x.end()+1] == '('): return m + '.' + w
        return w
    return re.sub(r"(?<![\w.])[A-Za-z_][\w.]*", f, s)
for m in MODS:
    for c, fs in re.findall(r'(?m)^  ([A-Z]\w*)\{(.*)\}$', src[m]):
        if all(': ' in x for x in split(fs)): ctor.setdefault(m + '.' + c, [Q(m, x.split(': ', 1)[1]) for x in split(fs)])
    for n, ps, rt, body in re.findall(r'(?m)^def ([\w.]+)\((.*)\) -> (.*):\n((?:  .*\n|\n)*)', src[m]):
        defs[m + '.' + n] = ([(x.split(': ', 1)[0].lstrip('+-'), Q(m, x.split(': ', 1)[1])) for x in split(ps)], Q(m, rt), m, body)
SC = ('U32', 'Bool', 'Nat')

def head(e):
    g = re.match(r'([\w.]+)([({])(.*)[)}]$', e, re.S)
    return (g[1], g[2], split(g[3])) if g else None
def carrier(f):
    ps = defs[f][0]
    for i, (n, t) in enumerate(ps):
        if n == 'a' and t == AR: return i
    for want in (('D.Br',), tuple(t for t in PROJ if t not in (PU, PB)), (PU, PB)):
        for i, (n, t) in enumerate(ps):
            if t in want: return i
    raise Exception('no array in ' + f)
def pr(t): return 'a' if t == AR else PROJ[t][0]
def pred(t): return 'v => ZP(A, v)' if t == 'Fa.Fz' else 'v => FP(A, v)' if t == 'Fa.Fe' else 'v => {%s(v) == A : Array<U32>}' % PROJ[t][0]
def proj(t, e): return e if t == AR else '%s(%s)' % (PROJ[t][0], e)
def iscall(e):
    h = head(e)
    return bool(h and h[1] == '(')
cnt = [0]
def bind(ti, to, inner, outer, h):
    cnt[0] += 1; s, k = 's%d' % cnt[0], 'k%d' % cnt[0]
    return 'Lb.BIND(%s, %s, %s, %s, %s => %s, %s, %s, %s => %s => %s)' % (ti, to, pred(ti), pred(to), s, outer(s), inner, prove(ti, inner, h), s, k, prove(to, outer(s), k))
def prove(t, e, h):
    g = head(e)
    if e.startswith('(') or not g or g[1] == '{':
        if g and g[2] and iscall(g[2][0]):
            f = head(g[2][0])[0]
            return bind(GQ[f][1] if f in GQ else defs[f][1], t, g[2][0], lambda s: '%s{%s}' % (g[0], ', '.join([s] + g[2][1:])), h)
        return 'Lb.RET(%s, %s, %s, %s)' % (t, pred(t), e, '(%s, {==})' % h if t == 'Fa.Fz' else h)
    f, _, a = g
    if f == 'Array.get': return 'UP(%s, Wg.rA, %s, %s, A, Wg.Q.get(%s, %s), %s)' % (PU, e, a[1], a[1], a[2], h)
    i = carrier(f)
    if iscall(a[i]):
        c = head(a[i])[0]; ti = PU if c == 'Array.get' else GQ[c][1] if c in GQ else defs[c][1]
        return bind(ti, t, a[i], lambda s: '%s(%s)' % (f, ', '.join(a[:i] + [s] + a[i+1:])), h)
    if f in GQ:
        q, rt = GQ[f]; ct = defs[f][0][i][1]
        return 'UP(%s, %s, %s, %s, A, Wg.Q.%s(%s), %s)' % (rt, pr(rt), e, proj(ct, a[i]), q, ', '.join(a), h)
    return '%s.v(A, %s, %s)' % (f.replace('.', '_'), ', '.join(a), '(%s, {==})' % h if f == 'Ln.fz_loop' else h)

def pat(p, t, used):
    p = p.lstrip('+')
    if p.startswith('('):
        xs = split(p[1:-1]); ts = [x.strip() for x in t.split(' & ')]
        return '(' + ', '.join(pat(x, y, used) for x, y in zip(xs, ts)) + ')'
    g = re.match(r'([\w.]+)\{(.*)\}$', p)
    if g:
        return g[1] + '{' + ', '.join(pat(x, y, used) for x, y in zip(split(g[2]), ctor.get(g[1], []))) + '}'
    if p.startswith('1n+'): return '1n+(+%s)' % p[3:]
    if t in SC and re.match(r'[a-z]\w*$', p) and p not in used: types[p] = t; return '+' + p
    if re.match(r'[a-z]\w*$', p): types[p] = t
    return p
types = {}
def block(ls, ind, t, used):
    out, i = [], 0
    while i < len(ls):
        l = ls[i].strip()
        g = re.match(r'(\(.*\)) = (\w+)$', l)
        if g:
            out += [ind + 'match %s:' % g[2], ind + '  case %s:' % pat(g[1], types[g[2]], used)]
            return out + block(ls[i+1:], ind + '    ', t, used)
        g = re.match(r'match (.*):$', l)
        if g:
            sc = split(g[1]); out.append(ind + l)
            dep = len(ls[i]) - len(ls[i].lstrip()); j = i + 1
            while j < len(ls):
                k = j + 1
                while k < len(ls) and len(ls[k]) - len(ls[k].lstrip()) > dep + 2: k += 1
                ps = split(ls[j].strip()[5:-1]); sv = dict(types)
                out.append(ind + '  case %s:' % ', '.join(pat(p, types[s], used) for p, s in zip(ps, sc)))
                out += block(ls[j+1:k], ind + '    ', t, used); types.clear(); types.update(sv); j = k
            return out
        g = re.match(r'(\+?\w+) = (.*)$', l)
        if g:
            types[g[1].lstrip('+')] = 'U32'; out.append(ind + '+' + g[1].lstrip('+') + ' = ' + g[2])
        else: out.append(ind + prove(t, l, 'hA0'))
        i += 1
    return out
def gen(f):
    ps, rt, m, body = defs[f]
    body = Q(m, body)
    body = body.replace('W.slice(False{}, W.PHead{}, W.avail(br, eof), out, pos, last, lim, eof, flo)', 'W.sl_last(last, eof, W.avail(br, eof), out, pos)')
    used = {y for x in re.findall(r'match (.*):', body) for y in split(x)}
    types.clear(); types.update(ps)
    c = carrier(f)
    sg = ', '.join(('+' if t in SC + ('List<&2, C.Mk>',) and n not in used else '') + '%s: %s' % (n, t) for n, t in ps)
    r = 'def %s.v(-A: Array<U32>, %s, +hA0: {%s == A : Array<U32>}) -> Lb.VP(%s, %s, %s(%s)):' % (f.replace('.', '_'), sg, proj(ps[c][1], ps[c][0]), rt, pred(rt), f, ', '.join(n for n, _ in ps))
    return '\n'.join([r] + block([l for l in body.split('\n') if l.strip()], '  ', rt, used)) + '\n'
HEAD = open(os.path.join(root, 'pgzip/par/proof/lvk.in')).read()
parts = dict(re.findall(r'(?s)#@@ (\w+)\n(.*?)(?=#@@ |\Z)', HEAD))
print(parts['head'])
for m, fs in DO:
    for f in fs.split():
        print(parts[f[1:]] if f[0] == '!' else gen(m + '.' + f))
print(parts['tail'])
