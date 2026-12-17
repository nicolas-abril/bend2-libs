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


# --- FormalOrderProof ---------------------------------------------------------------

@gen
def null_cases():
    return one(dict(null='{==}'), 'ih')


@gen
def stand_cases():
    s = {}
    s['integer', 'integer'] = 'standing_ok(W.i64_cmp(x0, y0))'
    s['float', 'float'] = 'floats_nan(FL.is_nan(x0), FL.is_nan(y0), x0, y0)'
    s['integer', 'float'] = 'numbers_ok(FL.is_nan(y0), FL.i64_cmp_f64(x0, y0))'
    s['float', 'integer'] = 'float_int_ok(x0, y0)'
    s['string', 'string'] = 'text_ok(x0, y0)'
    for t in TEMPORAL[:-1]:
        s[t, t] = 'temporal_ok(T.temporal_order(False{}, %s, %s))' % (con(t, 'x'), con(t, 'y'))
    for t in ('bytes', 'point', 'node', 'relationship', 'path'):
        s[t, t] = 'Unit{}'
    s['list1', 'list1'] = 'then_ok(FO.stand(x0, y0), FO.stand(A.cypher_list{x1}, A.cypher_list{y1}), E.compare3(x0, y0), E.compare3(A.cypher_list{x1}, A.cypher_list{y1}), stand_ok(x0, y0), stand_ok(A.cypher_list{x1}, A.cypher_list{y1}))'
    s['map0', 'map'] = 'maps_ok(Nil{}, y0)'
    s['map1', 'map'] = 'maps_ok(A.cypher_map_entry{x0, x1} <> x2, y0)'
    return cases(s, split=('bool', 'list', 'map'), bsplit=('bool', 'list'))


# --- FormalArithProof ---------------------------------------------------------------

def arith(op, duration_second, duration_first, integers):
    """duration_second, duration_first: the types of the other operand for which
    the calendar is asked"""
    s = {('integer', 'integer'): integers}
    for x in ORDER:
        if x in duration_second:
            s[x, 'duration'] = 'calendar_ok(T.temporal_%s(%s, %s), A.binary_%s{}, %s, %s, {==})' % (op, con(x, 'x'), con('duration', 'y'), op, con(x, 'x'), con('duration', 'y'))
        if x in duration_first:
            s['duration', x] = 'calendar_ok(T.temporal_%s(%s, %s), A.binary_%s{}, %s, %s, {==})' % (op, con('duration', 'x'), con(x, 'y'), op, con('duration', 'x'), con(x, 'y'))
    return s


OTHERS = [x for x in ORDER if x not in ('null', 'duration')]


@gen
def add_cases():
    s = arith('add', [x for x in OTHERS if x != 'list'], [x for x in OTHERS if x != 'list'], 'fits_ok(W.i64_add_checked(x0, y0))')
    s['bytes', 'bytes'] = 'Unit{}'
    return cases(s)


@gen
def sub_cases():
    return cases(arith('sub', OTHERS, [], 'fits_ok(W.i64_sub_checked(x0, y0))'))


@gen
def mul_cases():
    return cases(arith('mul', [], [], 'fits_ok(W.i64_mul_checked(x0, y0))'))


@gen
def div_cases():
    return cases(arith('div', [], [], 'by_ok(W.w_is_zero(y0), I.quotient(W.i64_divmod_checked(x0, y0)))'))


@gen
def mod_cases():
    return cases(arith('mod', [], [], 'by_ok(W.w_is_zero(y0), I.remainder(W.i64_divmod_checked(x0, y0)))'))


@gen
def pow_cases():
    return cases({})


@gen
def plus_cases():
    return one({})


@gen
def minus_cases():
    return one(dict(integer='fits_ok(W.i64_sub_checked(W.W64{0, 0}, x0))'))


# --- FormalStringsProof -------------------------------------------------------------

def string_cases(base, spec, proof):
    return cases({('string', 'string'): 'Equal.cong(Bool, R.CypherEval<A.CypherValue>, r => R.eval_ok{A.cypher_bool{r}}, %s, %s, %s)' % (base, spec, proof)})


@gen
def starts_with_cases():
    return string_cases('String.starts_with(x0, y0)', 'S.is_prefix(y0, x0)', 'starts_ok(y0, x0)')


@gen
def ends_with_cases():
    return string_cases('String.ends_with(x0, y0)', 'S.is_suffix(y0, x0)', 'ends_ok(x0, y0)')


@gen
def contains_cases():
    return string_cases('String.contains(x0, y0)', 'S.is_infix(y0, x0)', 'contains_ok(x0, y0)')


# --- FormalIndexProof ---------------------------------------------------------------

@gen
def index_cases():
    return one(dict(integer='Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, v => R.eval_ok{v}, E.index_items(W.i64_is_neg(x0), ws, W.i64_abs(x0)), S.index_signed(ws, W.i64_is_neg(x0), W.i64_abs(x0)), index_signed(ws, W.i64_is_neg(x0), W.i64_abs(x0)))')).replace('match a:', 'match b:')


@gen
def slice_cases():
    return one(dict(list='slice_list(x0, i, j)'))


# --- FormalProof ---------------------------------------------------------------------

@gen
def not_cases():
    return one({}, split=('bool',))


@gen
def is_null_cases():
    return one({})


@gen
def is_not_null_cases():
    return one({})


@gen
def key_cases():
    s = dict(map='Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, v => R.eval_ok{v}, E.value_or_null(R.map_get(k, x0)), F.entry(k, x0), entry_ok(k, x0))',
             node='entity_right(x0, k, x2)', relationship='entity_right(x0, k, x4)', point='Unit{}')
    for t in TEMPORAL:
        s[t] = 'component_right(T.temporal_property(%s, k))' % con(t, 'x')
    return one(s)


@gen
def label_cases():
    return one(dict(node='%contains_ok(label, x1) : O.Right(F.alive(x0, A.cypher_bool{_}), Bool.pick(R.CypherEval<A.CypherValue>, String.starts_with(x0, "deleted:"), E.deleted_entity_access(), R.eval_ok{A.cypher_bool{List.contains(~String, ~String.eq, x1, label)}}))\nalive_right(String.starts_with(x0, "deleted:"), A.cypher_bool{List.contains(~String, ~String.eq, x1, label)})'))


@gen
def element_cases():
    s = {}
    for x in ORDER:
        if x not in ('null', 'list'):
            s[x, 'string'] = 'key_right(%s, y0)' % con(x, 'x')
    s['list', None] = 'PI.index_right(x0, b)'
    return cases(s)


def all_h(var, text, split=()):
    return one(dict(), text, split).replace('match a:', 'match %s:' % var)


@gen
def true_and_cases():
    return one({}).replace('match a:', 'match y:')


@gen
def null_and_cases():
    return one({}, split=('bool',)).replace('match a:', 'match y:')


@gen
def false_or_cases():
    return one({}).replace('match a:', 'match y:')


@gen
def null_or_cases():
    return one({}, split=('bool',)).replace('match a:', 'match y:')


@gen
def xor_cases():
    return cases({}, split=('bool',))


def logic(op, stop, true_f, null_f):
    s = {stop: '{==}'}
    other = 'false' if stop == 'true' else 'true'
    s[other] = 'on_right(b, g, h, %s, rv => E.apply_binary(A.binary_%s{}, A.cypher_bool{%s{}}, rv), y => %s(y))' % (true_f, op, other.capitalize(), {'and': 'true_and_right', 'or': 'false_or_right'}[op])
    s['null'] = 'on_right(b, g, h, %s, rv => E.apply_binary(A.binary_%s{}, A.cypher_null{}, rv), y => %s(y))' % (null_f, op, {'and': 'null_and_right', 'or': 'null_or_right'}[op])
    for x in ORDER:
        if x not in ('bool', 'null'):
            s[x] = 'on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_%s{}, %s, rv), y => {==})' % (op, con(x, 'x'))
    return one(s, split=('bool',))


@gen
def and_cases():
    return logic('and', 'false', 'F.true_and', 'F.null_and')


@gen
def or_cases():
    return logic('or', 'true', 'F.true_and', 'F.null_or')


@gen
def bound_cases():
    return one(dict(integer='hf(FI.at{Some{x0}})', null='hf(FI.nowhere{})')).replace('match a:', 'match v:')


def outcome_cases(var, gives, other='h'):
    return '\n'.join(['  match %s:' % var, '    case O.undefined{}:', '      %s' % other, '    case O.fails{c}:', '      %s' % other, '    case O.gives{v}:'] + ['    ' + l for l in gives.split('\n')])


@gen
def glue_nil_cases():
    return outcome_cases('o', all_h('v', 'h'))


@gen
def glue_item_cases():
    return outcome_cases('sr', all_h('v', 'h'))


WALK = 'sr, acc, kept, F, ferr, ih'
TYPE_ERROR = '%Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{X}), R.eval_error{X}, ferr(X)) : O.Right(O.fails{"TypeError"}, _)\n{==}'


@gen
def truth_value_cases():
    s = dict(bool='walk_item(O.gives{A.cypher_bool{x0}}, R.eval_ok{A.cypher_bool{x0}}, {==}, %s)' % WALK,
             null='walk_item(O.gives{A.cypher_null{}}, R.eval_ok{A.cypher_null{}}, {==}, %s)' % WALK)
    for x in ORDER:
        if x not in s:
            s[x] = TYPE_ERROR.replace('X', 'R.runtime_non_boolean{R.value_type(%s)}' % con(x, 'x'))
    return one(s).replace('match a:', 'match v:')


@gen
def kept_value_cases():
    s = dict(true='walk_item(sp, gp, hp, %s)' % WALK, false='ih(None{})', null='ih(None{})')
    for x in ORDER:
        if x not in ('bool', 'null'):
            s[x] = TYPE_ERROR.replace('X', 'R.runtime_non_boolean{R.value_type(%s)}' % con(x, 'x'))
    return one(s, split=('bool',)).replace('match a:', 'match v:')


@gen
def over_value_cases():
    return one(dict(list='%Equal.sym(List<&2, List<&2, R.CypherBinding>>, E.item_rows_go(x0, x, u, Nil{}), F.rows_of(x, x0, u), rows_ok(x0, x, u, Nil{})) : O.Right(f(F.rows_of(x, x0, u)), k(_))\nhf(F.rows_of(x, x0, u))')).replace('match a:', 'match v:')


@gen
def values_value_cases():
    return one(dict(list='call_value(name, distinct, x0, db, u)')).replace('match a:', 'match v:')


@gen
def map_value_cases():
    return one(dict(list='Equal.cong(List<&2, A.CypherMapEntry>, R.CypherEval<A.CypherValue>, es => R.eval_ok{A.cypher_map{es}}, E.map_last_wins(E.entries_of(items, x0)), F.entries_of(items, x0), entries_ok(items, x0))')).replace('match a:', 'match v:')


@gen
def quantified_value_cases():
    return one(dict(list='quantifier_ok(kind, x0)')).replace('match a:', 'match v:')


def list_fold(name, spec, eval_, special):
    """ts: Nil, then its head split"""
    out = ['  match ts:', '    case Nil{}:', '      {==}']
    for x in names(('bool',)):
        out.append('    case %s <> +rest:' % pat(x, 'x'))
        out.append('      ' + special.get(x, 'Equal.cong(Bool, Bool, b => b, %s(rest), %s(rest), %s(rest))' % (eval_, spec, name)))
    return '\n'.join(out)


@gen
def some_true_cases():
    return list_fold('some_true_ok', 'F.some_true', 'E.has_true', dict(true='{==}'))


@gen
def some_false_cases():
    return list_fold('some_false_ok', 'F.some_false', 'E.has_false', dict(false='{==}'))


@gen
def some_null_cases():
    return list_fold('some_null_ok', 'F.some_null', 'E.values_have_null', dict(null='{==}'))


@gen
def two_true_cases():
    return list_fold('two_true_ok', 'F.two_true', 'E.has_two_true', dict(true='some_true_ok(rest)'))


@gen
def branch_cases():
    return one(dict(true='ht', false='hr', null='hr'), split=('bool',)).replace('match a:', 'match c:')


def main():
    d = sys.argv[1].rstrip('/') + '/'
    for f in ['FormalEqProof.bend', 'FormalOrderProof.bend', 'FormalArithProof.bend', 'FormalIndexProof.bend', 'FormalStringsProof.bend', 'FormalProof.bend']:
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
