"""Writes the value lemmas of FormalStringsProof.bend: everything after its
"# --- values" line (the lemmas above it are written by hand and kept).

    python3 cypher/tools/formal_strings_gen.py cypher/FormalStringsProof.bend

Each lemma splits both operands into the 18 constructors of a value: two
strings are closed by the string lemma of the operator (starts_ok, ends_ok,
contains_ok), every other pair by evaluation. Check with
`bend cypher/FormalStringsProof.bend`.
"""
import sys
EV = 'R.CypherEval<A.CypherValue>'
vals = [('cypher_null', 0), ('cypher_bool', 1), ('cypher_integer', 1), ('cypher_float', 1), ('cypher_string', 1),
        ('cypher_bytes', 1), ('cypher_date', 1), ('cypher_time', 2), ('cypher_local_time', 1),
        ('cypher_local_datetime', 2), ('cypher_datetime', 4), ('cypher_duration', 1), ('cypher_point', 1),
        ('cypher_list', 1), ('cypher_map', 1), ('cypher_node', 1), ('cypher_relationship', 1), ('cypher_path', 1)]

def pat(name, k, p):
    return 'A.%s{%s}' % (name, ', '.join('+%s%d' % (p, i) for i in range(k)))

# (lemma, operator, the semantics' function, Base's test of t and p, its string lemma's call)
ops = [
    ('starts_with_value', 'binary_starts_with', 'v_starts_with', 'String.starts_with(x0, y0)', 'S.is_prefix(y0, x0)', 'starts_ok(y0, x0)'),
    ('ends_with_value', 'binary_ends_with', 'v_ends_with', 'String.ends_with(x0, y0)', 'S.is_suffix(y0, x0)', 'ends_ok(x0, y0)'),
    ('contains_value', 'binary_contains', 'v_contains', 'String.contains(x0, y0)', 'S.is_infix(y0, x0)', 'contains_ok(x0, y0)'),
]
o = ['# --- values ----------------------------------------------------------------------\n']
for lemma, op, sem, base, spec, proof in ops:
    call = 'E.apply_binary(A.%s{}, a, b)' % op
    s = 'def %s(+a: A.CypherValue, +b: A.CypherValue) -> {%s == L.defined_as(S.%s(a, b), %s) : %s}:\n' % (lemma, call, sem, call, EV)
    s += '  match a:\n'
    for na, ka in vals:
        s += '    case %s:\n      match b:\n' % pat(na, ka, 'x')
        for nb, kb in vals:
            s += '        case %s:\n' % pat(nb, kb, 'y')
            if na == 'cypher_string' and nb == 'cypher_string':
                s += '          Equal.cong(Bool, %s, r => R.eval_ok{A.cypher_bool{r}}, %s, %s, %s)\n' % (EV, base, spec, proof)
            else:
                s += '          {==}\n'
    o.append(s)
path = sys.argv[1]
text = open(path).read()
mark = '\n# --- values'
head = text[:text.index(mark) + 1] if mark in text else text.rstrip('\n') + '\n\n'
open(path, 'w').write(head + '\n'.join(o))
