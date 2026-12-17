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


# --- FormalProof: the expression recursion ------------------------------------------

NULL = 'A.cypher_null{}'
LOOP0 = 'E.eval_loop{Nil{}, R.eval_ok{None{}}}'


def SP(m, part='1n', rows='Nil{}', so=NULL, u='u'):
    return 'F.meaning_of(~ask, %s, %s, %s, %s, db, %s, params)' % (m, part, rows, so, u)


def EV(m, turn='1n', rows='Nil{}', mode='E.eval_expr{}', u='u'):
    return 'E.eval_go(~ask, %s, %s, %s, %s, db, %s, params)' % (m, turn, rows, mode, u)


def RG(m, part='1n', rows='Nil{}', so=NULL, mode='E.eval_expr{}', u='u'):
    return 'right_go(~ask, %s, %s, %s, %s, %s, db, %s, params)' % (m, part, rows, so, mode, u)


def ON(m, f, k, hf, u='u'):
    return 'on_right(%s, %s, %s, %s, %s, %s)' % (SP(m, u=u), EV(m, u=u), RG(m, u=u), f, k, hf)


OPS = dict(eq=('FQ.v_eq(a, y)', 'PQ.eq_right(a, y)'), neq=('FQ.v_neq(a, y)', 'PQ.neq_right(a, y)'), **{'in': ('FQ.v_in(a, y)', 'PQ.in_right(y, a)')},
           lt=('FO.v_lt(a, y)', 'PO.lt_right(a, y)'), le=('FO.v_le(a, y)', 'PO.le_right(a, y)'), gt=('FO.v_gt(a, y)', 'PO.gt_right(a, y)'), ge=('FO.v_ge(a, y)', 'PO.ge_right(a, y)'),
           starts_with=('FS.v_starts_with(a, y)', 'PS.starts_with_right(a, y)'), ends_with=('FS.v_ends_with(a, y)', 'PS.ends_with_right(a, y)'), contains=('FS.v_contains(a, y)', 'PS.contains_right(a, y)'),
           add=('FA.v_add(a, y)', 'PA.add_right(a, y)'), sub=('FA.v_sub(a, y)', 'PA.sub_right(a, y)'), mul=('FA.v_mul(a, y)', 'PA.mul_right(a, y)'), div=('FA.v_div(a, y)', 'PA.div_right(a, y)'),
           mod=('FA.v_mod(a, y)', 'PA.mod_right(a, y)'), pow=('FA.v_pow(a, y)', 'PA.pow_right(a, y)'), xor=('F.v_xor(a, y)', 'xor_right(a, y)'))
ALLOPS = ['or', 'xor', 'and', 'eq', 'neq', 'lt', 'le', 'gt', 'ge', 'in', 'starts_with', 'ends_with', 'contains', 'add', 'sub', 'mul', 'div', 'mod', 'pow', 'is_null', 'is_not_null']


def binary(op):
    l, r = 'Some{left}', 'Some{right}'
    if op == 'is_null':
        return ON(l, 'a => F.v_binary(A.binary_is_null{}, a, %s)' % SP(r), 'value => R.eval_ok{A.cypher_bool{E.is_null(value)}}', 'a => is_null_right(a)')
    if op == 'is_not_null':
        return ON(l, 'a => F.v_binary(A.binary_is_not_null{}, a, %s)' % SP(r), 'value => R.eval_ok{A.cypher_bool{Bool.not(E.is_null(value))}}', 'a => is_not_null_right(a)')
    if op in ('and', 'or'):
        return '%s_right(%s, %s, %s, %s, %s, %s)' % (op, SP(l), EV(l), RG(l), SP(r), EV(r), RG(r))
    f, lemma = OPS[op]
    o = 'A.binary_%s{}' % op
    return ON(l, 'a => F.v_binary(%s, a, %s)' % (o, SP(r)), 'lv => R.eval_bind(A.CypherValue, A.CypherValue, %s, rv => E.apply_binary(%s, lv, rv))' % (EV(r), o),
              'a => ' + ON(r, 'y => ' + f, 'rv => E.apply_binary(%s, a, rv)' % o, 'y => ' + lemma))


def slice_body(start, stop):
    b = 'Some{base}'
    gs = lambda x: 'E.slice_bound_given(E.is_given(%s), %s)' % (x, EV(x))
    bind = lambda t, v, body: 'R.eval_bind(E.CypherSliceBound, A.CypherValue, %s, %s => %s)' % (t, v, body)
    w = lambda x: 'True{}' if x != 'None{}' else 'False{}'
    stepk = lambda b_, s_, t_: bind(gs('None{}'), 'p', 'E.finish_slice_bound(%s, %s, %s, p)' % (b_, s_, t_))
    inner = lambda v: 'i => F.on_bound(F.written(%s), %s, j => FI.v_slice(%s, i, j))' % (stop, SP(stop), v)
    f = 'v => F.on_bound(F.written(%s), %s, %s)' % (start, SP(start), inner('v'))
    k = 'b => ' + bind(gs(start), 's', bind(gs(stop), 't', stepk('b', 's', 't')))
    hf2 = 'i => bound_right(%s, %s, %s, %s, j => FI.v_slice(v, i, j), t => %s, j => PI.slice_right(v, i, j))' % (w(stop), SP(stop), EV(stop), RG(stop), stepk('v', 'PI.bound_of(i)', 't'))
    hf = 'v => bound_right(%s, %s, %s, %s, %s, s => %s, %s)' % (w(start), SP(start), EV(start), RG(start), inner('v'), bind(gs(stop), 't', stepk('v', 's', 't')), hf2)
    return ON(b, f, k, hf)


def walk(K, item, F_err, u_item='u'):
    """a walk's next item: K the expression of the rest"""
    return 'walk_item(%s, %s, %s, %s, acc, kept, l => %s, e => %s, k => %s)' % (
        SP(item, u=u_item), EV(item, u=u_item), RG(item, u=u_item), SP(K, '0n'), EV(K, '0n', mode='E.eval_loop{E.loop_push(kept, acc), l}'),
        F_err, RG(K, '0n', mode='E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}'))


def rows_walk(kind, K, rest_err):
    F = 'l => ' + EV(K, '0n', 'rest', 'E.eval_loop{E.loop_push(kept, acc), l}')
    ih = 'k => ' + RG(K, '0n', 'rest', mode='E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}')
    if kind == 'q':
        return 'walk_truth(%s, %s, %s, %s, acc, kept, %s, %s, %s)' % (SP('Some{where_expr}', u='row'), EV('Some{where_expr}', u='row'), RG('Some{where_expr}', u='row'), SP(K, '0n', 'rest'), F, rest_err, ih)
    return 'walk_where(where_expr, %s, %s, %s, %s, %s, %s, %s, acc, kept, %s, %s, %s)' % (
        SP('where_expr', u='row'), EV('where_expr', u='row'), RG('where_expr', u='row'),
        SP('Some{projection}', u='row'), EV('Some{projection}', u='row'), RG('Some{projection}', u='row'), SP(K, '0n', 'rest'), F, rest_err, ih)


def kinds():
    """(pattern of m, {(part, mode): body}) where a mode is expr, loop, case,
    or a (rows pattern, mode pattern) pair for a loop"""
    K = []
    lit = lambda body: {('1n', 'expr'): body}
    K.append(('None{}', lit('{==}')))
    K.append(('Some{A.expr_literal{+value}}', lit('{==}')))
    K.append(('Some{A.expr_variable{+name}}', lit('variable_right(name, u)')))
    K.append(('Some{A.expr_parameter{+name}}', lit('parameter_right(name, params)')))
    K.append(('Some{A.expr_property{+base, +k}}', lit(ON('Some{base}', 'v => F.v_key(v, k)', 'value => E.property_value(value, k)', 'v => key_right(v, k)'))))
    K.append(('Some{A.expr_label_test{+base, +label}}', lit(ON('Some{base}', 'v => F.v_label(v, label)', 'value => E.apply_label_test(value, label)', 'v => label_right(v, label)'))))
    K.append(('Some{A.expr_index{+base, +index}}', lit(ON('Some{base}', 'v => O.on(%s, i => F.v_element(v, i))' % SP('Some{index}'),
              'base_value => R.eval_bind(A.CypherValue, A.CypherValue, %s, index_value => E.apply_index(index_value, base_value))' % EV('Some{index}'),
              'v => ' + ON('Some{index}', 'i => F.v_element(v, i)', 'index_value => E.apply_index(index_value, v)', 'i => element_right(v, i)')))))
    K.append(('Some{A.expr_slice{+base, +start, +stop, Some{+step}}}', lit('Unit{}')))
    for st in ('None{}', 'Some{+start}'):
        for so in ('None{}', 'Some{+stop}'):
            K.append(('Some{A.expr_slice{+base, %s, %s, None{}}}' % (st, so), lit(slice_body(st.replace('+', ''), so.replace('+', '')))))
    K.append(('Some{A.expr_unary{+op, +arg}}', lit(ON('Some{arg}', 'v => F.v_unary(op, v)', 'value => E.apply_unary(op, value)', 'v => unary_right(op, v)'))))
    for op in ALLOPS:
        K.append(('Some{A.expr_binary{A.binary_%s{}, +left, +right}}' % op, lit(binary(op))))
    # lists, maps, calls
    li = 'Some{A.expr_list{items}}'
    K.append(('Some{A.expr_list{Nil{}}}', {('1n', 'expr'): 'glue_nil(%s, %s, %s)' % (SP('Some{A.expr_list{Nil{}}}', '0n'), EV('Some{A.expr_list{Nil{}}}', '0n', mode=LOOP0), RG('Some{A.expr_list{Nil{}}}', '0n', mode=LOOP0)),
                                          ('0n', 'loop'): '{==}'}))
    L = 'Some{A.expr_list{item <> rest}}'
    K.append(('Some{A.expr_list{+item <> +rest}}', {('1n', 'expr'): 'glue_nil(%s, %s, %s)' % (SP(L, '0n'), EV(L, '0n', mode=LOOP0), RG(L, '0n', mode=LOOP0)),
              ('0n', 'loop'): walk('Some{A.expr_list{rest}}', 'Some{item}', 'list_err(~ask, rest, E.loop_push(kept, acc), e, db, u, params)')}))
    for items, mp in (('Nil{}', 'Nil{}'), ('A.cypher_map_entry_expr{+key, +value} <> +rest', 'A.cypher_map_entry_expr{key, value} <> rest')):
        M = 'Some{A.expr_map{%s}}' % mp
        d = {('1n', 'expr'): 'map_right(%s, %s, %s, glue_nil(%s, %s, %s))' % (mp, SP(M, '0n'), EV(M, '0n', mode=LOOP0), SP(M, '0n'), EV(M, '0n', mode=LOOP0), RG(M, '0n', mode=LOOP0))}
        d[('0n', 'loop')] = '{==}' if items == 'Nil{}' else walk('Some{A.expr_map{rest}}', 'Some{value}', 'map_err(~ask, rest, E.loop_push(kept, acc), e, db, u, params)')
        K.append(('Some{A.expr_map{%s}}' % items, d))
    for args, ap in (('Nil{}', 'Nil{}'), ('+arg <> +rest', 'arg <> rest')):
        C = 'Some{A.expr_function{name, %s, distinct}}' % ap
        W, G = SP(C, '0n'), EV(C, '0n', mode=LOOP0)
        body = '%%pattern_ok(%s) : O.Right(F.call_of(~ask, _, name, distinct, db, u, params, %s), E.call_start(~ask, E.pattern_argument(%s), name, distinct, db, u, params, _ => E.call_values(%s, u, name, distinct, db)))\ncall_right(~ask, E.pattern_argument(%s), name, distinct, db, u, params, %s, %s, glue_nil(%s, %s, %s))' % (
            ap, W, ap, G, ap, W, G, W, G, RG(C, '0n', mode=LOOP0))
        d = {('1n', 'expr'): body}
        d[('0n', 'loop')] = '{==}' if args == 'Nil{}' else walk('Some{A.expr_function{name, rest, distinct}}', 'Some{arg}', 'call_err(~ask, name, rest, distinct, E.loop_push(kept, acc), e, db, u, params)')
        K.append(('Some{A.expr_function{+name, %s, +distinct}}' % args, d))
    # comprehensions, quantifiers, reduce
    LC = 'Some{A.expr_list_comprehension{variable, list, where_expr, projection}}'
    PC = 'Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}'
    Q = 'Some{A.expr_quantifier{kind, variable, list, where_expr}}'
    RD = 'Some{A.expr_reduce{accumulator, init, variable, list, expression}}'
    err = lambda m: 'e => rows_err(~ask, %s, rest, E.loop_push(kept, acc), e, db, u, params)' % m
    over = lambda body_f, body_k, body_h: 'over_right(%s, %s, %s, variable, u, %s, %s, %s)' % (SP('Some{list}'), EV('Some{list}'), RG('Some{list}'), body_f, body_k, body_h)
    K.append(('Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}}', {
        ('1n', 'expr'): over('each => ' + SP(LC, '0n', 'each'), 'item_rows => ' + EV(LC, '0n', 'item_rows', LOOP0), 'rows => glue_nil(%s, %s, %s)' % (SP(LC, '0n', 'rows'), EV(LC, '0n', 'rows', LOOP0), RG(LC, '0n', 'rows', mode=LOOP0))),
        ('0n', 'loop'): {'Nil{}': '{==}', '+row <> +rest': rows_walk('lc', LC, err(LC[5:-1]))}}))
    K.append(('Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}}', {
        ('1n', 'expr'): 'rows_right(ask(db, params, E.ask_pattern{pattern}, u), each => %s, matches => %s, rows => glue_nil(%s, %s, %s))' % (SP(PC, '0n', 'each'), EV(PC, '0n', 'matches', LOOP0), SP(PC, '0n', 'rows'), EV(PC, '0n', 'rows', LOOP0), RG(PC, '0n', 'rows', mode=LOOP0)),
        ('0n', 'loop'): {'Nil{}': '{==}', '+row <> +rest': rows_walk('pc', PC, err(PC[5:-1]))}}))
    K.append(('Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}}', {
        ('1n', 'expr'): over('each => F.on_list(%s, ts => O.gives{F.v_quantifier(kind, ts)})' % SP(Q, '0n', 'each'), 'item_rows => E.quantified(%s, kind)' % EV(Q, '0n', 'item_rows', LOOP0),
                             'rows => quantified_right(kind, %s, %s, glue_nil(%s, %s, %s))' % (SP(Q, '0n', 'rows'), EV(Q, '0n', 'rows', LOOP0), SP(Q, '0n', 'rows'), EV(Q, '0n', 'rows', LOOP0), RG(Q, '0n', 'rows', mode=LOOP0))),
        ('0n', 'loop'): {'Nil{}': '{==}', 'row <> +rest': rows_walk('q', Q, err(Q[5:-1]))}}))
    loopS = lambda v: 'E.eval_loop{Nil{}, R.eval_ok{Some{%s}}}' % v
    K.append(('Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}}', {
        ('1n', 'expr'): 'on_right(%s, %s, %s, start => F.over(%s, variable, u, each => %s), value => E.loop_over(%s, variable, u, item_rows => %s), start => %s)' % (
            SP('Some{init}'), EV('Some{init}'), RG('Some{init}'), SP('Some{list}'), SP(RD, '0n', 'each', 'start'), EV('Some{list}'), EV(RD, '0n', 'item_rows', loopS('value')),
            over('each => ' + SP(RD, '0n', 'each', 'start'), 'item_rows => ' + EV(RD, '0n', 'item_rows', loopS('start')), 'rows => ' + RG(RD, '0n', 'rows', 'start', loopS('start')))),
        ('0n', 'reduce'): {'Nil{}': '{==}', 'row <> +rest': 'walk_reduce(%s, %s, %s, next => %s, l => %s, e => rows_err(~ask, %s, rest, acc, e, db, u, params), n => %s)' % (
            SP('Some{expression}', u='R.cypher_binding{accumulator, v} <> row'), EV('Some{expression}', u='R.cypher_binding{accumulator, v} <> row'), RG('Some{expression}', u='R.cypher_binding{accumulator, v} <> row'),
            SP(RD, '0n', 'rest', 'next'), EV(RD, '0n', 'rest', 'E.eval_loop{acc, l}'), RD[5:-1], RG(RD, '0n', 'rest', 'n', 'E.eval_loop{acc, R.eval_ok{Some{n}}}'))}}))
    # CASE
    K.append(('Some{A.expr_case{None{}, Nil{}, +fallback}}', lit(RG('fallback'))))
    CR = 'Some{A.expr_case{None{}, rest, fallback}}'
    K.append(('Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}}', lit(ON('Some{when}', 'c => F.branch(c, %s, %s)' % (SP('Some{then}'), SP(CR)),
              'when_value => R.eval_bind(Bool, A.CypherValue, E.case_matches(E.eval_expr{}, when_value), matches => E.case_next(matches, _ => %s, _ => %s))' % (EV('Some{then}'), EV(CR)),
              'c => branch_right(c, %s, %s, %s, %s, %s, %s)' % (SP('Some{then}'), EV('Some{then}'), RG('Some{then}'), SP(CR), EV(CR), RG(CR))))))
    CN = 'Some{A.expr_case{Some{input}, Nil{}, fallback}}'
    K.append(('Some{A.expr_case{Some{+input}, Nil{}, +fallback}}', {
        ('1n', 'expr'): ON('Some{input}', '_ => ' + SP('fallback'), 'value => ' + EV(CN, '0n', mode='E.eval_case{value}'), 'v => ' + RG('fallback')),
        ('0n', 'case'): 'hv => %%Equal.sym(O.Outcome, %s, O.gives{v}, hv) : O.Right(O.on(_, _ => %s), %s)\n%s' % (SP('Some{input}'), SP('fallback'), EV('fallback'), RG('fallback'))}))
    CC = 'Some{A.expr_case{Some{input}, A.cypher_case_branch{copy, when, then} <> rest, fallback}}'
    CRS = 'Some{A.expr_case{Some{input}, rest, fallback}}'
    inner = lambda v: '%s => O.on(%s, w => O.on(FQ.v_eq(%s, w), c => F.branch(c, %s, %s)))' % (v, SP('Some{when}'), v, SP('Some{then}'), SP(CRS))
    case_body = ON('Some{when}', 'w => O.on(FQ.v_eq(v, w), c => F.branch(c, %s, %s))' % (SP('Some{then}'), SP(CRS)),
                   'when_value => R.eval_bind(Bool, A.CypherValue, E.case_matches(E.eval_case{v}, when_value), matches => E.case_next(matches, _ => %s, _ => %s))' % (EV('Some{then}'), EV(CRS, '0n', mode='E.eval_case{v}')),
                   'w => eq_branch(v, w, %s, %s, %s, %s, %s, %s(hv))' % (SP('Some{then}'), EV('Some{then}'), RG('Some{then}'), SP(CRS), EV(CRS, '0n', mode='E.eval_case{v}'), RG(CRS, '0n', mode='E.eval_case{v}')))
    K.append(('Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}}', {
        ('1n', 'expr'): 'on_right_eq(%s, %s, %s, %s, value => %s, v => hv => case_in(%s, v, hv, %s, %s, %s))' % (
            SP('Some{input}'), EV('Some{input}'), RG('Some{input}'), inner('v'), EV(CC, '0n', mode='E.eval_case{value}'), SP('Some{input}'), inner('x'), EV(CC, '0n', mode='E.eval_case{v}'), RG(CC, '0n', mode='E.eval_case{v}') + '(hv)'),
        ('0n', 'case'): '+hv => %%Equal.sym(O.Outcome, %s, O.gives{v}, hv) : O.Right(O.on(_, %s), %s)\n%s' % (SP('Some{input}'), inner('x'), EV(CC, '0n', mode='E.eval_case{v}'), case_body)}))
    # patterns, subqueries, the projection's marks
    K.append(('Some{A.expr_pattern{+pattern}}', lit('exists_right(ask(db, params, E.ask_pattern{pattern}, u))')))
    K.append(('Some{A.expr_exists{+pattern}}', lit('exists_right(ask(db, params, E.ask_pattern{pattern}, u))')))
    K.append(('Some{A.expr_exists_subquery{+tokens}}', lit('exists_right(ask(db, params, E.ask_exists{tokens}, u))')))
    K.append(('Some{A.expr_count_subquery{+tokens}}', lit('count_right(ask(db, params, E.ask_count{tokens}, u))')))
    for x in ('count_star', 'star', 'all'):
        K.append(('Some{A.expr_%s{}}' % x, lit('Unit{}')))
    return K


EXPRS = ['literal{_}', 'variable{_}', 'parameter{_}', 'property{_, _}', 'label_test{_, _}', 'index{_, _}', 'slice{_, _, _, _}', 'unary{_, _}', 'binary{_, _, _}',
         'function{_, _, _}', 'case{_, _, _}', 'list{_}', 'map{_}', 'list_comprehension{_, _, _, _}', 'pattern{_}', 'count_star{}', 'star{}', 'all{}',
         'quantifier{_, _, _, _}', 'exists{_}', 'exists_subquery{_}', 'count_subquery{_}', 'pattern_comprehension{_, _, _, _}', 'reduce{_, _, _, _, _}']


MODES = dict(expr='E.eval_expr{}', loop='E.eval_loop{+acc, R.eval_ok{+kept}}', looperr='E.eval_loop{_, R.eval_error{_}}', case='E.eval_case{+v}')


@gen
def main_cases():
    out = ['  match m part rows mode:']
    arm = lambda m, part, rows, mode, body: out.extend(['    case %s %s %s %s:' % (m, part, rows, mode)] + ['      ' + l for l in body.split('\n')])
    for m, bodies in kinds():
        for part in ('0n', '1n', '1n+1n+_'):
            for mk in ('expr', 'loop', 'looperr', 'case'):
                if mk == 'loop' and (part, 'reduce') in bodies:
                    for rows, b in bodies[(part, 'reduce')].items():
                        arm(m, part, rows, 'E.eval_loop{+acc, R.eval_ok{Some{+v}}}', b)
                    arm(m, part, '_', 'E.eval_loop{_, R.eval_ok{None{}}}', 'Unit{}')
                    continue
                b = bodies.get((part, mk), 'Unit{}')
                if isinstance(b, dict):
                    for rows, bb in b.items():
                        arm(m, part, rows, MODES[mk], bb)
                else:
                    arm(m, part, '_', MODES[mk] if b != 'Unit{}' else MODES[mk].replace('+', ''), b)
    import re
    return re.sub(r'(?<![+\w])([a-z][a-z_0-9]*) =>', r'+\1 =>', '\n'.join(out))


@gen
def loop_claim():
    walk = 'O.Right(glue(acc, kept, F.meaning_of(~ask, %s, 0n, rows, so_far, db, u, params)), E.eval_go(~ask, %s, 0n, rows, E.eval_loop{acc, R.eval_ok{kept}}, db, u, params))'
    out = ['  match m last:', '    case None{} _:', '      Unit']
    for p in ('A.expr_list{+items}', 'A.expr_map{+items}', 'A.expr_function{+name, +args, +distinct}', 'A.expr_list_comprehension{+x, +list, +where_expr, +projection}',
              'A.expr_pattern_comprehension{+x, +pattern, +where_expr, +projection}', 'A.expr_quantifier{+kind, +x, +list, +where_expr}'):
        q = 'Some{%s}' % p.replace('+', '')
        out += ['    case Some{%s} R.eval_ok{+kept}:' % p, '      ' + walk % (q, q), '    case Some{%s} R.eval_error{_}:' % p.replace('+', ''), '      Unit']
    q = 'Some{A.expr_reduce{a, init, x, list, e}}'
    out += ['    case Some{A.expr_reduce{+a, +init, +x, +list, +e}} R.eval_ok{Some{+v}}:',
            '      O.Right(F.meaning_of(~ask, %s, 0n, rows, v, db, u, params), E.eval_go(~ask, %s, 0n, rows, E.eval_loop{acc, R.eval_ok{Some{v}}}, db, u, params))' % (q, q),
            '    case Some{A.expr_reduce{_, _, _, _, _}} R.eval_ok{None{}}:', '      Unit', '    case Some{A.expr_reduce{_, _, _, _, _}} R.eval_error{_}:', '      Unit']
    for x in EXPRS:
        if x.split('{')[0] not in ('list', 'map', 'function', 'list_comprehension', 'pattern_comprehension', 'quantifier', 'reduce'):
            out += ['    case Some{A.expr_%s} _:' % x, '      Unit']
    return '\n'.join(out)


@gen
def rows_err_cases():
    return """  match m rows:
    case A.expr_list_comprehension{_, _, _, _} Nil{}:
      {==}
    case A.expr_list_comprehension{_, _, _, _} _ <> _:
      {==}
    case A.expr_pattern_comprehension{_, _, _, _} Nil{}:
      {==}
    case A.expr_pattern_comprehension{_, _, _, _} _ <> _:
      {==}
    case A.expr_quantifier{_, _, _, _} Nil{}:
      {==}
    case A.expr_quantifier{_, _, _, _} _ <> _:
      {==}
    case A.expr_reduce{_, _, _, _, _} Nil{}:
      {==}
    case A.expr_reduce{_, _, _, _, _} _ <> _:
      {==}
""" + '\n'.join('    case A.expr_%s _:\n      Unit{}' % x for x in EXPRS if x.split('{')[0] not in ('list_comprehension', 'pattern_comprehension', 'quantifier', 'reduce'))


@gen
def pattern_ok_cases():
    out = ['  match args:', '    case Nil{}:', '      {==}', '    case _ <> _ <> _:', '      {==}']
    for x in EXPRS:
        out += ['    case [A.expr_%s]:' % x, '      {==}']
    return '\n'.join(out)


@gen
def truth_value_of_cases():
    s = {}
    for x in ORDER:
        if x not in ('bool', 'null'):
            s[x] = 'none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)'
    for x in ('bool', 'null'):
        s[x] = '%%Equal.cong(Maybe<&2, A.CypherValue>, A.CypherValue, m => or_default(m, %s), Some{%s}, Some{v}, e) : {g == R.eval_ok{_} : R.CypherEval<A.CypherValue>}\nh' % (con(x, 'x'), con(x, 'x'))
    return one(s).replace('match a:', 'match w:')


# --- FormalFunctionsProof ------------------------------------------------------------

FUNCTIONS = [('size', 'f_size'), ('head', 'f_head'), ('last', 'f_last'), ('tail', 'f_tail'), ('keys', 'f_keys'), ('labels', 'f_labels'), ('type', 'f_type'),
             ('coalesce', 'f_coalesce'), ('nodes', 'f_nodes'), ('relationships', 'f_relationships'), ('length', 'f_length'), ('abs', 'f_abs'), ('sign', 'f_sign'),
             ('toboolean', 'f_to_boolean'), ('tolower', 'f_to_lower'), ('reverse', 'f_reverse'), ('tostring', 'f_to_string')]


def head_split(name, spec, eval_, special):
    out = ['  match ws:', '    case Nil{}:', '      {==}']
    for x in ORDER:
        out.append('    case %s <> +rest:' % pat(x, 'x'))
        out.append('      ' + special.get(x, '%s(rest)' % name))
    return '\n'.join(out)


@gen
def nodes_ok_cases():
    return head_split('nodes_ok', 'SF.path_nodes', 'R.path_nodes', dict(node='Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, l => %s <> l, R.path_nodes(rest), SF.path_nodes(rest), nodes_ok(rest))' % con('node', 'x')))


@gen
def rels_ok_cases():
    return head_split('rels_ok', 'SF.path_relationships', 'R.path_relationships', dict(relationship='Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, l => %s <> l, R.path_relationships(rest), SF.path_relationships(rest), rels_ok(rest))' % con('relationship', 'x')))


@gen
def coalesce_ok_cases():
    out = ['  match args:', '    case Nil{}:', '      {==}']
    for x in ORDER:
        out.append('    case %s <> +rest:' % pat(x, 'x'))
        out.append('      ' + ('coalesce_ok(rest)' if x == 'null' else '{==}'))
    return '\n'.join(out)


def one_arg(fname, spec):
    """the cases of a function of one argument"""
    s = {}
    if fname == 'size':
        s['list'] = 'Equal.cong(U32, R.CypherEval<A.CypherValue>, n => R.eval_ok{A.int(n)}, R.runtime_list_length(A.CypherValue, x0), SF.count(x0), count_ok(x0))'
    if fname == 'last':
        s['list'] = 'Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, v => R.eval_ok{v}, E.value_or_null(R.runtime_list_last(A.CypherValue, x0)), SF.final(x0), last_ok(x0))'
    if fname == 'keys':
        s['map'] = 'Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, l => R.eval_ok{A.cypher_list{l}}, R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(x0)), SF.key_strings(x0), keys_ok(x0))'
        s['node'] = 'alive_right(String.starts_with(x0, "deleted:"), R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(x2)), SF.key_strings(x2), keys_ok(x2))'
        s['relationship'] = 'alive_right(String.starts_with(x0, "deleted:"), R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(x4)), SF.key_strings(x4), keys_ok(x4))'
    if fname == 'labels':
        s['node'] = 'alive_right(String.starts_with(x0, "deleted:"), R.runtime_list_map(String, A.CypherValue, label => A.cypher_string{label}, x1), SF.strings(x1), strings_ok(x1))'
    if fname == 'nodes':
        s['path'] = 'Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, l => R.eval_ok{A.cypher_list{l}}, R.path_nodes(x0), SF.path_nodes(x0), nodes_ok(x0))'
    if fname == 'relationships':
        s['path'] = 'Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, l => R.eval_ok{A.cypher_list{l}}, R.path_relationships(x0), SF.path_relationships(x0), rels_ok(x0))'
    if fname == 'length':
        s['path'] = 'Equal.cong(U32, R.CypherEval<A.CypherValue>, n => R.eval_ok{A.int(n)}, R.runtime_list_length(A.CypherValue, R.path_relationships(x0)), SF.count(SF.path_relationships(x0)), length_ok(x0))'
    if fname == 'abs':
        s['integer'] = 'abs_int(W.i64_is_neg(x0), x0)'
    if fname == 'sign':
        s['integer'] = 'sign_int(W.i64_cmp(x0, W.W64{0, 0}))'
        s['float'] = 'sign_float(FL.lt(x0, FL.F64{0, 0}), FL.gt(x0, FL.F64{0, 0}))'
    if fname == 'toboolean':
        s['string'] = 'text_truth_ok(String.eq(String.to_lower(String.trim(x0)), "true"), String.eq(String.to_lower(String.trim(x0)), "false"))'
    if fname == 'tostring':
        for t in TEMPORAL:
            s[t] = 'shown_ok(T.show_temporal(%s))' % con(t, 'x')
        s['point'] = 'Unit{}'
    split = ('list',) if fname in ('head', 'tail') else ('bool',) if fname == 'tostring' else ()
    return one(s, split=split)


@gen
def function_cases():
    out = []
    for name, f in FUNCTIONS:
        out.append('def %s_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.%s{}, args), E.apply_function_at("%s", name, False{}, args, db)):' % (f, f, name))
        if name == 'coalesce':
            out += ['  match args:', '    case Nil{}:', '      {==}', '    case +a <> +rest:',
                    '      coalesce_ok(a <> rest)', '']
            continue
        body = one_arg(name, f)
        out += ['  match args:', '    case Nil{}:', '      {==}'] + sum([['    case %s <> _ <> _:' % pat(x, 'x'), '      {==}'] for x in ORDER], []) + ['    case +a <> Nil{}:', '      %s_one(name, a, db)' % f, '']
        one_def = ['def %s_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.%s{}, a), E.apply_function_at("%s", name, False{}, [a], db)):' % (f, f, name)] + [l for l in body.split('\n')] + ['']
        # the one-argument lemma first
        k = len(out) - 1
        while not out[k].startswith('def '):
            k -= 1
        out[k:k] = one_def
    return '\n'.join(out)


@gen
def chain_cases():
    out = []
    n = len(FUNCTIONS)

    def rest(i):
        t = 'None{}'
        for name, f in reversed(FUNCTIONS[i:]):
            t = 'Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "%s"), Some{SF.%s{}}, %s)' % (name, f, t)
        return t
    for i in reversed(range(n)):
        name, f = FUNCTIONS[i]
        goal = 'O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.%s{}}, %s), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db))' % (f, rest(i + 1))
        nxt = 'chain_%d(String.eq(String.to_lower(name), "%s"), name, args, db, {==})' % (i + 1, FUNCTIONS[i + 1][0]) if i + 1 < n else 'told_right(E.apply_function(name, False{}, args, db))'
        out += ['def chain_%d(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "%s") : Bool}) -> %s:' % (i, name, goal),
                '  match c:', '    case True{}:',
                '      %%Equal.sym(String, String.to_lower(name), "%s", N.string_eq(String.to_lower(name), "%s", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "%s"), ec))) : O.Right(SF.apply(SF.%s{}, args), E.apply_function_at(_, name, False{}, args, db))' % (name, name, name, f),
                '      %s_right(name, args, db)' % f, '    case False{}:', '      ' + nxt, '']
    return '\n'.join(out)


def main():
    d = sys.argv[1].rstrip('/') + '/'
    for f in ['FormalEqProof.bend', 'FormalOrderProof.bend', 'FormalArithProof.bend', 'FormalIndexProof.bend', 'FormalStringsProof.bend', 'FormalFunctionsProof.bend', 'FormalProof.bend']:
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
