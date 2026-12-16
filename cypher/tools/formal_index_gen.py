"""Writes FormalIndexProof.bend: the proof that the evaluator's e[e'] and
slices return what FormalIndex.bend defines.

    python3 cypher/tools/formal_index_gen.py cypher/FormalIndexProof.bend

Generated are the case analyses: a value's 18 constructors, and the 33 shapes
of a U32 against the literal 0 (bit k is the lowest 1, or no bit is), which is
how `match index: case 0` of R.runtime_list_get and R.runtime_list_drop
reduces. The rest of the text is written by hand, in this file. Check with
`bend cypher/FormalIndexProof.bend`.
"""
import sys
vals=[('cypher_null',0),('cypher_bool',1),('cypher_integer',1),('cypher_float',1),('cypher_string',1),('cypher_bytes',1),('cypher_date',1),('cypher_time',2),('cypher_local_time',1),('cypher_local_datetime',2),('cypher_datetime',4),('cypher_duration',1),('cypher_point',1),('cypher_list',1),('cypher_map',1),('cypher_node',1),('cypher_relationship',1),('cypher_path',1)]
def pats(p):
    return [(n, "A.%s{%s}" % (n, ', '.join('+%s%d' % (p, i) for i in range(k)))) for n, k in vals]
def vcases(p, ind, special, default='{==}'):
    """the 18 cases of a value; special maps a constructor to (pattern, body)"""
    out = ''
    for n, pat in pats(p):
        if n in special:
            pat, body = special[n]
        else:
            body = default
        out += "%scase %s:\n" % (ind, pat)
        out += ''.join("%s  %s\n" % (ind, l) for l in body.split('\n'))
    return out
def zero_pat(k):
    """a U32 whose lowest 1 is bit k (k < 32), or 0 (k = 32)"""
    inner = 'WNil{}' if k == 32 else ('WCon{True{}, t}' if k < 31 else 'WCon{True{}, WNil{}}')
    for _ in range(min(k, 32)):
        inner = 'WCon{False{}, %s}' % inner
    return 'U32{%s}' % inner
def zero_cases(ind):
    return ''.join("%scase %s:\n%s  {==}\n" % (ind, zero_pat(k), ind) for k in range(33))

T = open(__file__.replace('formal_index_gen.py', 'formal_index_proof.tpl')).read()
T = T.replace('@ZERO_CASES@', zero_cases('    '))
T = T.replace('@INDEX_CASES@', vcases('x', '    ', {
    'cypher_list': ('A.cypher_list{+ws}', 'match i:\n' + vcases('y', '  ', {
        'cypher_integer': ('A.cypher_integer{+n}', 'index_signed(ws, W.i64_is_neg(n), W.i64_abs(n))')}).rstrip('\n'))}))
T = T.replace('@SLICE_CASES@', vcases('x', '    ', {
    'cypher_list': ('A.cypher_list{+ws}', 'slice_list(ws, start, stop)')}))
for k, v in [('@EV@', 'R.CypherEval<A.CypherValue>'), ('@MV@', 'Maybe<&2, A.CypherValue>'), ('@LV@', 'List<&2, A.CypherValue>'), ('@V@', 'A.CypherValue')]:
    T = T.replace(k, v)
open(sys.argv[1], 'w').write(T)
