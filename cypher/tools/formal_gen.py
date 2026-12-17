"""Writes the case analyses of the proofs about values: the lemmas of
FormalEqProof.bend, FormalOrderProof.bend, FormalArithProof.bend,
FormalIndexProof.bend and FormalStringsProof.bend that split their operands
into the 18 constructors of a value.

    python3 cypher/tools/formal_gen.py cypher

A proof file holds lines "# gen: NAME"; the text from such a line to the next
blank-line-separated "# end" line is this script's. Everything else in the
files is written by hand and kept.
"""
import sys

# (name, its pattern with # for the prefix of its variables)
P = dict(null='null{}', bool='bool{+#0}', true='bool{True{}}', false='bool{False{}}', integer='integer{+#0}', float='float{+#0}',
         string='string{+#0}', bytes='bytes{+#0}', date='date{+#0}', time='time{+#0, +#1}', local_time='local_time{+#0}',
         local_datetime='local_datetime{+#0, +#1}', datetime='datetime{+#0, +#1, +#2, +#3}', duration='duration{+#0}',
         point='point{+#0}', list='list{+#0}', list0='list{Nil{}}', list1='list{+#0 <> +#1}', map='map{+#0}', map0='map{Nil{}}',
         map1='map{A.cypher_map_entry{+#0, +#1} <> +#2}', node='node{A.cypher_node_value{+#0, +#1, +#2}}',
         relationship='relationship{A.cypher_relationship_value{+#0, +#1, +#2, +#3, +#4}}', path='path{+#0}',
         path0='path{Nil{}}', path1='path{+#0 <> +#1}')
ORDER = ['null', 'bool', 'integer', 'float', 'string', 'bytes', 'date', 'time', 'local_time', 'local_datetime', 'datetime',
         'duration', 'point', 'list', 'map', 'node', 'relationship', 'path']
TEMPORAL = ['date', 'time', 'local_time', 'local_datetime', 'datetime', 'duration']
SPLIT = dict(bool=['true', 'false'], list=['list0', 'list1'], map=['map0', 'map1'], path=['path0', 'path1'])


def names(split):
    return [y for x in ORDER for y in (SPLIT[x] if x in split else [x])]


def pat(name, p):
    return 'A.cypher_' + P[name].replace('#', p)


def con(name, p):
    return pat(name, p).replace('+', '')


def look(special, x, y, default):
    for k in ((x, y), (x, None), (None, y)):
        if k in special:
            return special[k]
    return default


def cases(special, default='{==}', split=(), bsplit=None, whole=()):
    """match a and b; special[(x, y)], special[(x, None)] or special[(None, y)]
    is the text of a case (lines), else default. A case (x, '*') does not match
    b. split: the types whose constructors' arguments are matched too, in a and
    in b (bsplit); whole: values of a for which b is not split."""
    out = ['  match a:']
    for x in names(split):
        out.append('    case %s:' % pat(x, 'x'))
        if (x, '*') in special:
            out += ['      ' + l for l in special[(x, '*')].split('\n')]
            continue
        out.append('      match b:')
        for y in names(() if x in whole else split if bsplit is None else bsplit):
            out.append('        case %s:' % pat(y, 'y'))
            out += ['          ' + l for l in look(special, x, y, default).split('\n')]
    return '\n'.join(out)


def one(special, default='{==}', split=()):
    out = ['  match a:']
    for x in names(split):
        out.append('    case %s:' % pat(x, 'x'))
        out += ['      ' + l for l in special.get(x, default).split('\n')]
    return '\n'.join(out)


GEN = {}


def gen(f):
    GEN[f.__name__] = f
    return f


# --- FormalEqProof ------------------------------------------------------------------

@gen
def eq_cases():
    s = {}
    s['integer', 'integer'] = 'truth_ok(W.w_eq(x0, y0))'
    s['float', 'float'] = 'truth_ok(FL.eq(x0, y0))'
    s['integer', 'float'] = 'truth_ok(Cmp.is_eq(FL.i64_cmp_f64(x0, y0)))'
    s['float', 'integer'] = 'truth_ok(Cmp.is_eq(FL.i64_cmp_f64(y0, x0)))'
    s['string', 'string'] = s['node', 'node'] = s['relationship', 'relationship'] = 'truth_ok(String.eq(x0, y0))'
    for t in TEMPORAL:
        s[t, t] = 'truth_ok(T.temporal_eq(%s, %s))' % (con(t, 'x'), con(t, 'y'))
    s['bytes', 'bytes'] = s['point', 'point'] = 'Unit{}'
    for i, x in (('path0', 'Nil{}'), ('path1', 'x0 <> x1')):
        for j, y in (('path0', 'Nil{}'), ('path1', 'y0 <> y1')):
            s[i, j] = 'path_ok(%s, %s)' % (x, y)
    s['list1', 'list1'] = 'both_ok(FQ.eq3(x0, y0), FQ.eq3(A.cypher_list{x1}, A.cypher_list{y1}), E.ternary_eq(x0, y0), E.ternary_eq(A.cypher_list{x1}, A.cypher_list{y1}), eq3_ok(x0, y0), eq3_ok(A.cypher_list{x1}, A.cypher_list{y1}))'
    s['map1', 'map'] = '''%take_ok(y0, x0) : Agree(FQ.entry_eq(FQ.take(y0, x0), other => FQ.eq3(x1, other), others => FQ.eq3(A.cypher_map{x2}, A.cypher_map{others})), E.ternary_eq.entry(_, other => E.ternary_eq(x1, other), others => E.ternary_eq(A.cypher_map{x2}, A.cypher_map{others})))
entry_ok(FQ.take(y0, x0), x1, x2, other => eq3_ok(x1, other), others => eq3_ok(A.cypher_map{x2}, A.cypher_map{others}))'''
    return cases(s, split=('bool', 'list', 'map', 'path'), whole=('map1',))


@gen
def in_cases():
    return one(dict(list='in_answer(FQ.in3(a, x0), E.membership_go(a, x0, False{}), in3_ok(x0, a, False{}))')).replace('match a:', 'match b:')


@gen
def step_cases():
    s = {}
    for x in ORDER:
        if x not in ('node', 'relationship'):
            s[x, '*'] = s[None, x] = 'Unit{}'
    eq = 'path_both(%s, FQ.same_path(xr, yr), R.value_eq(A.cypher_path{xr}, A.cypher_path{yr}), ih)'
    s['node', 'node'] = s['relationship', 'relationship'] = eq % 'String.eq(x0, y0)'
    s['node', 'relationship'] = s['relationship', 'node'] = eq % 'False{}'
    return cases(s)


def main():
    d = sys.argv[1].rstrip('/') + '/'
    for f in ['FormalEqProof.bend', 'FormalOrderProof.bend', 'FormalArithProof.bend', 'FormalIndexProof.bend', 'FormalStringsProof.bend']:
        try:
            text = open(d + f).read()
        except FileNotFoundError:
            continue
        out, rest = '', text
        while '# gen: ' in rest:
            i = rest.index('# gen: ')
            i = rest.rindex('\n', 0, i) + 1
            j = rest.index('\n', i)
            name = rest[i:j].split('# gen: ')[1].strip()
            k = rest.index('# end', j)
            k = rest.rindex('\n', 0, k) + 1
            out += rest[:j + 1] + GEN[name]() + '\n'
            rest = rest[k:]
        open(d + f, 'w').write(out + rest)


main()
