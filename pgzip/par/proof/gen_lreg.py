# Expands the short hand of lgr.in, lmb.in, lspec.in into the .bend files:
# python3 gen_lreg.py NAME.in NAME.bend. L, [[x]], [!x!], $FX etc.
import os, sys, re
FX = [('z','L'),('I','Nat'),('N','Nat'),('n','U32'),('d','Nat'),('Q','Nat'),('lim','U32'),('e0','Nat'),('m','Nat'),('P','Nat'),('Q6','Nat')]
KO = [('K','R4.Km'),('out','L')]
R0 = [('T0','Arr.D.BT'),('W0','L'),('G0','L'),('done0','L'),('D0','L')]
def p(s, v): return ', '.join('%s%s: %s' % (s, a, b) for a, b in v)
def a(v): return ', '.join(x for x, _ in v)
EV = 'hd h2 hn hzI hN15 hNd hN64 hNU hK hlim h3 hQ hQl em hm hh32 hQ6 hP hme hq hqp hPb hlE dF1 FL lf ef dF2 FD ld ed hh hF1 hF2'.split()
MT = 'o tl o2 pad B hI hpd hT hBz hIB htl hob hD hout gz hxm'.split()
here = os.path.dirname(os.path.abspath(__file__))
GB = open(os.path.join(here, '../../../gzip-frame/proof/gb1.bend')).read()
def names(t):
    out, dep = [], 0
    for i, ch in enumerate(t):
        if ch in '({[<': dep += 1
        elif ch in ')}]' or (ch == '>' and t[i-1] not in '-='): dep -= 1
        if dep == 0 and (i == 0 or t[i-2:i] == ', '): out.append(re.match(r'[+-]?([\w.]+):', t[i:]).group(1))
    return ', '.join(out)
def sig(n):
    i = GB.index('def ' + n + '('); return GB[i + len(n) + 5:GB.index('\n    ->', i) - 1]
def cut(s, a, b): return s[s.index(a):s.index(b)].rstrip(', ')
# a member's fields (gsn's MX) as gb1's SH.q takes them; a bad header's
# (HC.q); gb1's BBF up to its last call
MXP = cut(sig('SH.q'), '+flg: U32', '+h4: {').replace('KM', 'K')
HBP = cut(sig('HC.q'), '+flg: U32', '+hoN: {')
BBP = cut(sig('BBF'), '+body: ', '+h4: {').replace('Gn.MX<', 'Gn.MX<')
b = GB[GB.index('def BBF('):]; b = b[b.index('  match mx:'):b.index('      SH.q(')]
BBB = re.sub(r'(?<![\w.])(TOB|HR|RCN|TKN|TKL|PKC|NXT)\(', r'Gb1.\1(', b)
MXP, HBP, BBP, BBB = (re.sub(r'(?<![\w.])P(?![\w.(])', 'Pb', x) for x in (MXP, HBP, BBP, BBB))
HBT = HBP[:HBP.index(', +hY: {')]
BBM = re.sub(r'\+ho3: \{.*?\}, ', '', BBP)
MXF = re.sub(r'(^|, )\+(?=\w+: )', r'\1', MXP)
t = open(sys.argv[1]).read()
# a line `#@ NAME = text` names text, written @@NAME after it
defs = dict(re.findall(r'(?m)^#@ (\w+) = (.*)$', t))
while re.search(r'@@\w', t): t = re.sub(r'@@(\w+)', lambda m: defs[m[1]], t)
t = re.sub(r'(?m)^#@ .*\n', '', t).replace('$-MXF', MXF)
for n, v in (('BBM', BBM), ('HBT', HBT), ('MXP', MXP), ('HBP', HBP), ('BBP', BBP)):
    t = t.replace('${' + n + '}', ', '.join('+' + x for x in names(v).split(', '))).replace('$+' + n, v).replace('$' + n, names(v))
t = t.replace('$BBB', BBB)
for n, v in (('EV', EV), ('MT', MT)):
    t = t.replace('$%s{+}' % n, ', '.join('+' + x for x in v)).replace('$%s{}' % n, ', '.join(v))
for n, v in (('FX', FX), ('KO', KO), ('R0', R0)):
    t = t.replace('$+' + n, p('+', v)).replace('$-' + n, p('-', v)).replace('$' + n, a(v))
t = re.sub(r'\[\[(.*?)\]\]', r'{\1 == True{} : Bool}', t)
t = re.sub(r'\[!(.*?)!\]', r'{\1 == False{} : Bool}', t)
t = t.replace('@WN', 'Wp.win(z, I, N)').replace('@A(', 'Arr.AR.toArr(')
t = re.sub(r'(?<![\w.])L(?![\w.{])', 'List<&2, U32>', t)
# the lanes' regions run at floor 0 (their copies are not checked against
# the member's start: PAR-PLAN.md's open item): every lemma's floor 0
sys.path.insert(0, os.path.join(here, '../../../deflate/proof'))
import mbparam
open(sys.argv[2], 'w').write(mbparam.consumer(t, sys.argv[2], '0'))
