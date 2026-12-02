# Generates proof/dfsa.bend and proof/dfsb.bend: the stored path's code
# lemmas (level0's CP.ok / WD.ok / FAST.ok, sbany's BLKG.ok .. OUTG.ok) over
# any perfect tree t of depth d instead of Pk.packr(d, rs). The bytes list
# is TLd(d, t) (every byte of t, last first), so the models (acp, awd, afast,
# abg, aloopS, fslS, L0.sl) are level0/sbany's own, at rs = TLd(d, t).
# Usage: python3 proof/gen_dfs.py   (run from deflate/)
import re

def defs(path):
    src = open(path).read().split('\n')
    out = {}; cur = None; buf = []
    for ln in src:
        m = re.match(r'^def ([A-Za-z0-9_.]+)\(', ln)
        if m:
            if cur: out[cur] = buf
            cur = m.group(1); buf = [ln]; continue
        if cur is None: continue
        if ln.startswith(' ') or ln.strip() == '':
            buf.append(ln)
        else:
            out[cur] = buf; cur = None; buf = []
    if cur: out[cur] = buf
    for k in out:
        while out[k] and out[k][-1].strip() == '': out[k].pop()
    return out

L0D = defs('proof/level0.bend')
SBD = defs('proof/sbany.bend')

# regenerated name -> (module alias where it now lives, index of its rs arg)
REG = {}

def params(sig):
    # top-level params of a def line
    i = sig.index('(') + 1; depth = 0; cur = ''; ps = []
    while True:
        c = sig[i]
        if c in '({[<': depth += 1
        if c in ')}]>':
            if depth == 0: break
            depth -= 1
        if c == ',' and depth == 0:
            ps.append(cur.strip()); cur = ''
        else:
            cur += c
        i += 1
    ps.append(cur.strip())
    return ps

def split_args(s, i):
    # s[i] is just after '(' ; returns (list of (start, end)), index after ')'
    depth = 0; start = i; spans = []
    while True:
        c = s[i]
        if c in '({[':
            depth += 1
        elif c in ')}]':
            if depth == 0:
                spans.append((start, i)); return spans, i + 1
            depth -= 1
        elif c == ',' and depth == 0:
            spans.append((start, i)); start = i + 1
        i += 1

ID = re.compile(r'(?<![A-Za-z0-9_.])([A-Za-z_][A-Za-z0-9_.]*)\(')

def calls(txt, alias, local, here):
    out = ''; pos = 0
    for m in ID.finditer(txt):
        if m.start() < pos: continue
        name = m.group(1)
        base = name
        for pre in ('L0.', 'SB.', 'Ow.'):
            if name.startswith(pre) and name[len(pre):] in REG:
                base = name[len(pre):]
        if base in REG:
            mod, ri = REG[base]
            newname = base if mod == here else mod + '.' + base
            spans, end = split_args(txt, m.end())
            args = [calls(txt[a:b], alias, local, here) for a, b in spans]
            if args[ri].strip() in ('rs', 'os'):
                args[ri] = ' @T@' if ri > 0 else '@T@'
            out += txt[pos:m.start()] + newname + '(' + ','.join(args) + ')'
            pos = end
        elif name in local:
            out += txt[pos:m.start()] + alias + '.' + name + '('
            pos = m.end()
        else:
            out += txt[pos:m.end()]
            pos = m.end()
    return out + txt[pos:]

def rewrite(lines, alias, local, here):
    txt = '\n'.join(l for l in lines if not re.match(r'^\s*\+t = Pk\.packr\(d, rs\)$', l))
    txt = txt.replace('+rs: List<&2, U32>', '+t: Arr.D.BT', 1)
    txt = txt.replace('+hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}', '+hl: {Arr.AR.perf(d, t) == True{} : Bool}', 1)
    txt = txt.replace('Pk.packr(d, rs)', 't')
    txt = calls(txt, alias, local, here)
    tl = 'TLd(d, t)' if here == 'TA' else 'TA.TLd(d, t)'
    txt = re.sub(r'(?<![A-Za-z0-9_.])rs(?![A-Za-z0-9_])', tl, txt)
    txt = txt.replace('@T@', 't')
    return txt

def gen(name, src, alias, here):
    return rewrite(src[name], alias, set(src.keys()) - set(REG.keys()), here)

HEADA = open('proof/dfsa.head').read()
HEADB = open('proof/dfsb.head').read()

REG['rd'] = ('TA', 2)
REG['le.ok'] = ('TA', 3)
partA = []
for n in ['CP.ok', 'WD.ok', 'FAST.ok']:
    REG[n] = ('TA', params(L0D[n][0]).index('+rs: List<&2, U32>'))
for n in ['CP.ok', 'WD.ok', 'FAST.ok']:
    partA.append(gen(n, L0D, 'L0', 'TA'))
for n in ['BLKG.ok', 'STEPG.ok', 'LOOPG.ok', 'OUTG.ok']:
    REG[n] = ('TB', params(SBD[n][0]).index('+rs: List<&2, U32>'))
partB = []
for n in ['BLKG.ok', 'STEPG.ok', 'LOOPG.ok', 'OUTG.ok']:
    partB.append(gen(n, SBD, 'SB', 'TB'))
# the regenerated calls into dfsa are spelled A.<name>; dfsb imports dfsa as A
open('proof/dfsa.bend', 'w').write(HEADA + '\n' + '\n\n'.join(partA) + '\n')
open('proof/dfsb.bend', 'w').write(HEADB + '\n' + '\n\n'.join(partB) + '\n')
