# Writes SpecStaticProof.bend from spec_static_proof.tpl: run in cypher/.
import os, re
here = os.path.dirname(os.path.abspath(__file__))
spec = open(os.path.join(here, '..', 'SpecStatic.bend')).read()
tpl = open(os.path.join(here, 'spec_static_proof.tpl')).read()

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
    return re.sub(r'(?<![\w.])(join_all|opt|entry_values|readings|test_if|when_reading)\(', r'S.\1(', of)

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

def not_logic():
    return '\n'.join([f'    case A.binary_{o}{{}}:\n      no_type({{True{{}} == False{{}} : Bool}}, r, h)' for o in LOGIC] + [f'    case A.binary_{o}{{}}:\n      {{==}}' for o in OPS])

def leaves():
    yield 'Nil{}', None, None
    for kind in KINDS:
        yield kind % ('A.cypher_pattern_chain{%s, Nil{}}' % NODE) + ' <> ps1', None, None
        yield (kind % ('A.cypher_pattern_chain{start, A.cypher_relationship_segment{%s, %s} <> segments}' % (REL, NODE)) + ' <> ps1',
               kind % 'A.cypher_pattern_chain{start, segments}' + ' <> ps1', kind)

VARS.append('ps1')

def walk_met():
    out = ['    case Nil{}:\n      {==}']
    own, rown = 'ST.bind_maybe(x, ST.st_node{}, out)', 'ST.bind_maybe(r, ST.st_rel{}, all)'
    ans = lambda p, o, rd: f'SEM.sx({p}, {o}, SEM.read_{rd}{{}}, ST.sagg_forbidden{{}})'
    for ps, more, _ in leaves():
        if ps == 'Nil{}':
            continue
        out.append(f'    case {plus(ps)}:\n      match fm:')
        for fm, pat in (('form_tested{}',) * 2, ('form_exists{}',) * 2, ('form_matched{v, c, f}', 'form_matched{+v, +c, +f}')):
            end = f'within({fm}, Nil{{}}, all, out, a)'
            rest = more or 'ps1'
            rs = f'S.parts_readings({rest}, all, out)'
            body = lambda m: f'element_met(props, test, all, {own}, within({fm}, {rest}, all, out, a), {rs}, {end}, {m}, m2 => walk_met({rest}, {fm}, all, out, a, m2))'
            if more:
                inner = f"SEM.sx_element({ans('props', 'all', 'value')}, {ans('test', own, 'test')}, within({fm}, {rest}, all, out, a))"
                e = f'element_met(rprops, rtest, all, {rown}, {inner}, S.node_readings({NODE}, all, out, {rs}), {end}, m, m1 => {body("m1")})'
            else:
                e = body('m')
            out.append(f'        case {pat}:\n          {e}')
    return '\n'.join(out)

def enter():
    out = []
    for name, rd, fm, params in (('enter_tested', 'test', 'form_tested{}', ''), ('enter_exists_value', 'value', 'form_exists{}', ''), ('enter_exists_test', 'test', 'form_exists{}', ''),
            ('enter_matched_value', 'value', 'form_matched{v, c, f}', '-v: String, -c: Maybe<&2, A.CypherExpr>, -f: A.CypherExpr, '), ('enter_matched_test', 'test', 'form_matched{v, c, f}', '-v: String, -c: Maybe<&2, A.CypherExpr>, -f: A.CypherExpr, ')):
        w = f'within({fm}, ps, ST.bind_parts(ps, s), s, a)'
        if name == 'enter_tested':
            w = f'SEM.sx_bound(ST.bound_in(ST.bind_parts(ps, Nil{{}}), s), {w})'
        out.append(f'def {name}(ps: List<&2, A.CypherPatternPart>, {params}-s: S.Scope(), -a: ST.SAgg) -> {{SEM.sx(Some{{form({fm}, ps)}}, s, SEM.read_{rd}{{}}, a) == {w} : R.CypherEval<ST.SType>}}:\n  match ps:')
        for ps, _, _ in leaves():
            out.append(f'    case {ps}:\n      {{==}}')
        out.append('')
    return '\n'.join(out[:-1])

# what each rule gives: its premises' answers (c1 for e1, ...), composed
ANSWERS = dict(
    Literal='({==}, {==})', Parameter='({==}, {==})',
    Variable='same(s, a, A.expr_variable{x}, t, typed_ok(ST.scope_get(x, s), SEM.serr("UndefinedVariable"), t, h), {==})',
    Property='m_property(e, k, s, a, t, r, c1, h)', LabelTest='m_label(e, l, s, a, t, c1)', Index='m_index(e, i, s, a, t, ti, r, c1, c2, h)',
    Slice='slice1(e, i, k, by, s, a, t, read(s, a, e, t, c1), opt_met(i, s, a, S.opt(k, S.opt(by, Nil{})), ts, c2))',
    Not='m_not(e, s, a, c1)', Sign='m_sign(op, h, e, s, a, t, c1)', Logic='m_logic(op, h, e, f, s, a, c1, c2)', Operator='m_operator(op, e, f, s, a, t, u, r, c1, c2, h)',
    Call='m_call(f, es, s, a, ts, r, hf, hr, c1, h)', Aggregate='m_aggregate(f, es, d, s, ts, r, hf, c1, h)', CountStar='({==}, {==})',
    Shortest='m_shortest(f, p, s, a, hf, c1)', CaseWhen='m_case_when(input, c, w, e, rest, other, s, a, tc, t, r, c0, c1, c2, c3)',
    CaseElse='m_case_else(input, other, s, a, ti, ts, c1, c2)', ListOf='m_list(es, s, a, ts, c1)', MapOf='m_map(items, s, a, ts, c1)',
    Comprehension='m_comprehension(x, e, w, f, s, a, t, u, c1, c2, c3)', Quantifier='m_quantifier(q, x, e, w, s, a, t, c1, c2)',
    Reduce='m_reduce(y, i, x, e, f, s, a, ti, t, u, c1, c2, c3)', Exists='m_exists(p, s, a, c1)', PatternComprehension='m_matched(x, p, w, e, s, a, t, c1, c2, c3)',
    ExistsQuery='({==}, {==})', CountQuery='({==}, {==})',
    TestValue='test_ok(SEM.sx(Some{e}, s, SEM.read_test{}, a), t, read_tested(s, a, e, t, c1), h)', TestPattern='m_test_pattern(p, s, a, h, c1)',
    NoTypes='{==}', MoreTypes='MoreMet{t, ts, {==}, c1, c2}', NoReadings='Unit{}', ValueReading='(SomeValue{t, c1}, c2)', TestReading='(c1, c2)')

def complete():
    out = []
    for (name, fields, of), body in zip(rules(), re.findall(r'\n  [A-Z]\w+\{(.*?)\n  \}', spec[spec.index('type Valid<'):], re.S)):
        prem = dict(re.findall(r'(e\d): Valid<(.*)>,', body))
        fs = ', '.join(('' if d or n in prem or n == 'of' else '+') + n for d, n in fields)
        e = re.sub(r'\bc(\d)\b', lambda m: f"complete({qualify(prem['e' + m.group(1)])}, e{m.group(1)})", ANSWERS[name])
        out.append(f'    case S.{name}{{{fs}}}:\n      %Equal.sym(S.Judgment, j, {qualify(of)}, of) : Met(_)\n      {e}')
    return '\n'.join(out)

# the template's shorthands
def short(t):
    t = re.sub(r'# \(«V m».*?out\.\)\n\n', '', t, flags=re.S)
    t = re.sub('«V= ([^»]*) ; ([^»]*)»', r'{SEM.sx(\1, s, SEM.read_value{}, a) == R.eval_ok{\2} : R.CypherEval<ST.SType>}', t)
    t = re.sub('«V ([^»]*)»', r'SEM.sx(\1, s, SEM.read_value{}, a)', t)
    t = re.sub('«H ([^»]*)»', r'{SEM.sx(Some{\1}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}', t)
    t = re.sub('«I ([^»]*)»', r'+rd => u => q => sound(\1, s, rd, a, u, q)', t)
    t = re.sub('«J ([^»]*)»', r'+s1 => +a1 => +rd => u => q => sound(\1, s1, rd, a1, u, q)', t)
    return re.sub('«G ([^»]*)»', r'S.HasType(s, a, \1, t)', t)

PARTS = dict(INVERT=invert, BINARY=binary, SHORTEST=shortest, HEAD_TEST=head_test, NOT_LOGIC=not_logic, WALK_MET=walk_met, ENTER=enter, COMPLETE=complete, SOUND_PATTERNS=sound_patterns)

def main():
    t = re.sub(r'@([A-Z_]+)@', lambda m: PARTS[m.group(1)](), tpl)
    open(os.path.join(here, '..', 'SpecStaticProof.bend'), 'w').write(short(t))

if __name__ == '__main__':
    main()
