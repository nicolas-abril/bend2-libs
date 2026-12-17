# Writes SpecStaticProof.bend from spec_static_proof.tpl: run in cypher/.
import os, re
here = os.path.dirname(os.path.abspath(__file__))
spec = open(os.path.join(here, '..', 'SpecStatic.bend')).read()
tpl = open(os.path.join(here, 'spec_static_proof.tpl')).read()

TYPES = 'any null bool int float string list{_} map node rel path value'.split()

def join_null():
    return '\n'.join(f"    case ST.st_{t if '{' in t else t + '{}'}:\n      {{==}}" for t in TYPES)

# the rules: name, fields, and the judgment each concludes
def rules():
    body = spec[spec.index('type Valid<'):spec.index('\ndef HasType')]
    out = []
    for m in re.finditer(r'\n  ([A-Z]\w+)\{(.*?)\n  \}', body, re.S):
        fields = re.findall(r'(?:^|[\n,])\s*(-?)(\w+): ', m.group(2))
        of = re.search(r'of: \{j == (.*) : Judgment\}', m.group(2)).group(1)
        out.append((m.group(1), fields, of))
    return out

def qualify(of):
    of = re.sub(r'(?<![\w.])(has_type|is_test|have_types|are_valid|as_value|as_test)\{', r'S.\1{', of)
    return re.sub(r'(?<![\w.])(join_all)\(', r'S.\1(', of)

def invert():
    return invert_as('Inv', {k: 'Typed{ts, e1, {==}}' for k in ('ListOf', 'MapOf')})

# what each rule says of a motive that only some conclusions meet
def invert_as(motive, answers):
    out = []
    for name, fields, of in rules():
        fs = ', '.join(n for _, n in fields)
        used = answers.get(name, 'Unit{}')
        out.append(f'    case S.{name}{{{fs}}}:\n      %Equal.sym(S.Judgment, j, {qualify(of)}, of) : {motive}(_)\n      {used}')
    return '\n'.join(out)

LOGIC = 'or xor and'.split()
OPS = 'eq neq lt le gt ge in starts_with ends_with contains add sub mul div mod pow is_null is_not_null'.split()

def binary():
    out = []
    for o in LOGIC:
        out.append(f'    case A.binary_{o}{{}}:\n      c_logic(A.binary_{o}{{}}, {{==}}, e, f, s, a, t, ie, if, h)')
    for o in OPS:
        out.append(f'    case A.binary_{o}{{}}:\n      c_operator(A.binary_{o}{{}}, e, f, s, a, t, ie, if, h)')
    return '\n'.join(out)

EXPRS = dict(literal='v', variable='v', parameter='v', property='b, n', label_test='b, n', index='b, i', slice='b, i, j, k', unary='o, x',
    binary='o, x, y', function='n, xs, d', case='i, bs, f', list='xs', map='xs', list_comprehension='v, l, c, f', pattern='p', count_star='', star='', all='',
    quantifier='k, v, l, c', exists='p', exists_subquery='q', count_subquery='q', pattern_comprehension='v, p, c, f', reduce='v, i, x, l, f')

def shortest():
    out = []
    for e, fs in EXPRS.items():
        c = f'A.expr_{e}{{{fs}}}'
        if e == 'pattern':
            out.append(f"""    case {c} <> Nil{{}}:
      match distinct:
        case True{{}}:
          no_error(«G A.expr_function{{name, [{c}], True{{}}}}», SEM.serr("UnexpectedSyntax"), t, h)
        case False{{}}:
          first_k(w(True{{}}, a), R.eval_ok{{ST.st_any{{}}}}, t, «G A.expr_function{{name, [{c}], False{{}}}}», h, u => hw => hg =>
            shortest_of(name, p, s, a, t, hf, iw(True{{}}, a, u, hw), hg))
    case {c} <> (y <> ys):
      not_one_pattern(distinct, name, {c} <> (y <> ys), s, a, t, w, h)""")
        else:
            out.append(f'    case {c} <> ys:\n      not_one_pattern(distinct, name, {c} <> ys, s, a, t, w, h)')
    return '\n'.join(out)

def head_test():
    return invert_as('HeadTest', {'TestReading': 'e1'})

# the cases of patterns: for each expression that has one, no part left, then
# for each kind of part its start node and its first relationship and node
FORMS = [
    ('A.expr_pattern{%s}', 'within_map(t, %s, %s, %s, %s)', 'c_pattern(read, %(ps)s, s, a, t, %(inner)s, h, g => %(walk)s)'),
    ('A.expr_exists{%s}', 'within_map(t, %s, %s, %s, %s)', 'c_exists(read, %(ps)s, s, a, t, %(walk)s)'),
    ('A.expr_pattern_comprehension{v, %s, c, f}', 'comprehension_map(S.Valid<S.are_valid{S.test_if(all, ST.sagg_forbidden{}, c)}> & Projected<all, ST.local(a), f, t>, %s, %s, %s, %s)', 'c_matched(read, v, %(ps)s, c, f, s, a, t, %(walk)s)'),
]
KINDS = ['A.pattern_part_anonymous{%s}', 'A.pattern_part_named{kv, %s}', 'A.pattern_part_shortest{kv, ka, %s}']
VARS = 'kv ka v c f x labels props test start r dir kinds range rprops rtest segments ps'.split()
NODE = 'A.cypher_node_pattern{x, labels, props, test}'
REL = 'A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}'

def plus(t):
    return re.sub(r'(?<![\w.+{])\b(%s)\b(?!\{)' % '|'.join(VARS), r'+\1', re.sub(r'\{(%s)\b' % '|'.join(VARS), r'{+\1', t))

def sound_patterns():
    out = []
    def case(form, ps, body):
        out.append(f"        case {plus(form % ('A.cypher_pattern{%s}' % ps))}:")
        out.append("          +all = SEM.sx_names(read, %s, s)" % (form % ('A.cypher_pattern{%s}' % ps)))
        out.append("          +out = SEM.sx_outside(read, s)")
        out.append('          ' + body)
    for form, fmap, close in FORMS:
        def walk(ps): return f"SEM.sx(Some{{{form % ('A.cypher_pattern{%s}' % ps)}}}, all, SEM.read_within{{out}}, a)"
        def sub(ps, g): return f"sound(Some{{{form % ('A.cypher_pattern{%s}' % ps)}}}, all, SEM.read_within{{out}}, a, t, {g})"
        hyp = 'g' if 'expr_pattern{' in form else 'h'
        at_ = lambda m, own: f'+rd => u => q => sound({m}, {own}, rd, ST.sagg_forbidden{{}}, u, q)'
        readings = lambda ps: f'S.parts_readings({ps}, all, out)'
        own = 'ST.bind_maybe(x, ST.st_node{}, out)'
        rown = 'ST.bind_maybe(r, ST.st_rel{}, all)'
        element = lambda p, t, o, rest: f'SEM.sx_element(SEM.sx({p}, all, SEM.read_value{{}}, ST.sagg_forbidden{{}}), SEM.sx({t}, {o}, SEM.read_test{{}}, ST.sagg_forbidden{{}}), {rest})'
        # none left
        if 'compre' in form:
            w = 'c_matched_end(c, f, all, out, a, t, «J c», «J Some{f}», h)'
        else:
            w = f'(ok_inj(ST.st_bool{{}}, t, {hyp}), no_readings())'
        case(form, 'Nil{}', close % dict(ps='Nil{}', inner='R.eval_ok{ST.st_bool{}}', walk=w))
        for kind in KINDS:
            P = 'ComprehensionClaim(A.cypher_pattern{%s}, c, f, all, out, a, t)' if 'compre' in form else 'WithinClaim(A.cypher_pattern{%s}, all, out, t)'
            ps = kind % ('A.cypher_pattern_chain{%s, Nil{}}' % NODE) + ' <> ps'
            w = (f'element_k(props, test, all, {own}, {walk("ps")}, t, {P % ps}, {at_("props", "all")}, {at_("test", own)}, {hyp}, g1 => k1 => '
                 + fmap % (readings('ps'), f'S.node_readings({NODE}, all, out, {readings("ps")})', f'd => k1({readings("ps")}, d)', sub('ps', 'g1')) + ')')
            case(form, ps, close % dict(ps=ps, inner=element('props', 'test', own, walk('ps')), walk=w))
            ps = kind % ('A.cypher_pattern_chain{start, A.cypher_relationship_segment{%s, %s} <> segments}' % (REL, NODE)) + ' <> ps'
            more = kind % 'A.cypher_pattern_chain{start, segments}' + ' <> ps'
            rest2 = element('props', 'test', own, walk(more))
            mid = f'S.node_readings({NODE}, all, out, {readings(more)})'
            w = (f'element_k(rprops, rtest, all, {rown}, {rest2}, t, {P % ps}, {at_("rprops", "all")}, {at_("rtest", rown)}, {hyp}, g1 => k1 => '
                 f'element_k(props, test, all, {own}, {walk(more)}, t, {P % ps}, {at_("props", "all")}, {at_("test", own)}, g1, g2 => k2 => '
                 + fmap % (readings(more), readings(ps), f'd => k1({mid}, k2({readings(more)}, d))', sub(more, 'g2')) + '))')
            case(form, ps, close % dict(ps=ps, inner=element('rprops', 'rtest', rown, rest2), walk=w))
    return '\n'.join(out)

# the template's shorthands
def short(t):
    t = re.sub(r'# \(«V m».*?out\.\)\n\n', '', t, flags=re.S)
    t = re.sub('«V ([^»]*)»', r'SEM.sx(\1, s, SEM.read_value{}, a)', t)
    t = re.sub('«H ([^»]*)»', r'{SEM.sx(Some{\1}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}', t)
    t = re.sub('«I ([^»]*)»', r'+rd => u => q => sound(\1, s, rd, a, u, q)', t)
    t = re.sub('«J ([^»]*)»', r'+s1 => +a1 => +rd => u => q => sound(\1, s1, rd, a1, u, q)', t)
    return re.sub('«G ([^»]*)»', r'S.HasType(s, a, \1, t)', t)

PARTS = dict(JOIN_NULL=join_null, INVERT=invert, BINARY=binary, SHORTEST=shortest, HEAD_TEST=head_test, SOUND_PATTERNS=sound_patterns)

def main():
    t = re.sub(r'@([A-Z_]+)@', lambda m: PARTS[m.group(1)](), tpl)
    open(os.path.join(here, '..', 'SpecStaticProof.bend'), 'w').write(short(t))

if __name__ == '__main__':
    main()
