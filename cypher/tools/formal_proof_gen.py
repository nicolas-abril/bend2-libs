"""Writes FormalProof.bend from its "# --- generated" line on (the lemmas above
it are written by hand and kept).

    python3 cypher/tools/formal_proof_gen.py cypher/FormalProof.bend

The evaluator (ExprEval.eval_go) is a structural recursion on the expression,
so the proof is one too (sound_go): each operator's lemma takes the claims of
its operands and the value the semantics gives each (s: None where it gives
none), and closes the operator's own claim by cases on those values. A list
literal's, a call's and a map literal's items are walked by the evaluator with
the previous item's result pending (eval_items / eval_entries), so they are
proved for any items already evaluated (Claim with `items` True).

A value is split into its 18 constructors (19 with the two Booleans), so the
cases are generated; each closes by evaluation ({==}), by a rewrite with an
operand's claim, or by a lemma. Check with `bend cypher/FormalProof.bend`
(add --verdict for the kernel).
"""
import sys

EV = 'R.CypherEval<A.CypherValue>'
MV = 'Maybe<&2, A.CypherValue>'
ENV = 'List<&2, R.CypherBinding>'
CTX = f'+db: R.CypherDatabase, +u: {ENV}, +p: {ENV}'

VALS = [('cypher_null', 0), ('cypher_bool', 1), ('cypher_integer', 1), ('cypher_float', 1),
        ('cypher_string', 1), ('cypher_bytes', 1), ('cypher_date', 1), ('cypher_time', 2),
        ('cypher_local_time', 1), ('cypher_local_datetime', 2), ('cypher_datetime', 4),
        ('cypher_duration', 1), ('cypher_point', 1), ('cypher_list', 1), ('cypher_map', 1),
        ('cypher_node', 1), ('cypher_relationship', 1), ('cypher_path', 1)]


def pats(p, split_bool=True):
    """(pattern, term) for every value constructor; fields named p0, p1, ..."""
    out = []
    for n, k in VALS:
        if n == 'cypher_bool' and split_bool:
            out += [('A.cypher_bool{True{}}', 'A.cypher_bool{True{}}'),
                    ('A.cypher_bool{False{}}', 'A.cypher_bool{False{}}')]
        else:
            fs = [f'{p}{i}' for i in range(k)]
            out.append((f"A.{n}{{{', '.join('+' + x for x in fs)}}}", f"A.{n}{{{', '.join(fs)}}}"))
    return out


def vmatch(var, body, ind, split_bool=False):
    return f"{ind}match {var}:\n" + ''.join(f"{ind}  case {p}:\n{ind}    {body}\n" for p, _ in pats('x', split_bool))


def claim(lhs, spec):
    return f'{{{lhs} == L.defined_as({spec}, {lhs}) : {EV}}}'


def hyp(name, e, s):
    return f'+{name}: {claim(f"go(db, u, p, {e})", s)}'


def to_ok(e, v):
    """the rewrite that turns go(e) into eval_ok{v}, from e's claim h<e> (P follows)"""
    return f'%Equal.sym({EV}, go(db, u, p, {e}), R.eval_ok{{{v}}}, h{e})'


o = []
o.append(f'''# --- generated ----------------------------------------------------------------------

# e evaluated, as eval does
def go(db: R.CypherDatabase, u: {ENV}, p: {ENV}, e: A.CypherExpr) -> {EV}:
  E.eval_go(e, 1n, Nil{{}}, E.eval_expr{{}}, db, u, p)

# the claim for e
def Ok(+db: R.CypherDatabase, +u: {ENV}, +p: {ENV}, +e: A.CypherExpr) -> Type:
  {claim('go(db, u, p, e)', 'F.sem(e, db, u)')}

# an operand's result, then k of its value
def bindv(r: {EV}, k: A.CypherValue -> {EV}) -> {EV}:
  R.eval_bind(A.CypherValue, A.CypherValue, r, k)
''')

# --- one operand: NOT, IS NULL, IS NOT NULL, e.k --------------------------------------
o.append('# --- one operand: NOT, IS NULL, IS NOT NULL, e.k -------------------------------------\n')


def value_lemma(name, impl, spec):
    return f"def {name}(+v: A.CypherValue) -> {claim(impl, spec)}:\n{vmatch('v', '{==}', '  ')}"


o.append(value_lemma('not_value', 'E.apply_unary(A.unary_not{}, v)', 'F.v_not(v)'))
o.append(value_lemma('is_null_value', 'R.eval_ok{A.cypher_bool{E.is_null(v)}}', 'F.v_is_null(False{}, v)'))
o.append(value_lemma('is_not_null_value', 'R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}}', 'F.v_is_null(True{}, v)'))

o.append(f'''def prop_found(m: {MV}) -> {EV}:
  E.maybe_fold(A.CypherValue, {EV}, m, R.eval_ok{{A.cypher_null{{}}}}, property => R.eval_ok{{property}})

def prop_pick(c: Bool, +value: A.CypherValue, +x: {MV}, +w: A.CypherValue, ih: {{prop_found(x) == R.eval_ok{{w}} : {EV}}}) -> {{prop_found(Bool.pick({MV}, c, Some{{value}}, x)) == R.eval_ok{{Bool.pick(A.CypherValue, c, value, w)}} : {EV}}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      ih

def prop_map(+name: String, entries: List<&2, A.CypherMapEntry>) -> {{prop_found(R.map_get(name, entries)) == R.eval_ok{{F.pairs_get(name, entries)}} : {EV}}}:
  match entries:
    case Nil{{}}:
      {{==}}
    case A.cypher_map_entry{{+key, +value}} <> +rest:
      prop_pick(String.eq(name, key), value, R.map_get(name, rest), F.pairs_get(name, rest), prop_map(name, rest))

# a property of an entity that is not deleted
def prop_alive(c: Bool, +err: {EV}, +x: {EV}, +w: A.CypherValue, h: {{x == R.eval_ok{{w}} : {EV}}}) -> {{Bool.pick({EV}, c, err, x) == L.defined_as(Bool.pick({MV}, c, None{{}}, Some{{w}}), Bool.pick({EV}, c, err, x)) : {EV}}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      h
''')
pv = f"def property_value(+v: A.CypherValue, +name: String) -> {claim('E.property_value(v, name)', 'F.v_key(v, name)')}:\n  match v:\n"
alive = 'prop_alive(String.starts_with(id, "deleted:"), E.deleted_entity_access(), prop_found(R.map_get(name, properties)), F.pairs_get(name, properties), prop_map(name, properties))'
for p, t in pats('x', False):
    if 'cypher_node{' in p:
        pv += "    case A.cypher_node{A.cypher_node_value{+id, labels, +properties}}:\n      " + alive + "\n"
    elif 'cypher_relationship{' in p:
        pv += "    case A.cypher_relationship{A.cypher_relationship_value{+id, kind, start, end, +properties}}:\n      " + alive + "\n"
    elif 'cypher_map{' in p:
        pv += f"    case {p}:\n      prop_map(name, x0)\n"
    else:
        pv += f"    case {p}:\n      {{==}}\n"
o.append(pv)

# a lemma for k applied to one operand: (name, k, spec function of v, value lemma call, extra params)
UNARY = [
    ('not_ok', 'v => E.apply_unary(A.unary_not{}, v)', 'F.v_not', 'not_value(v)', ''),
    ('is_null_ok', 'v => R.eval_ok{A.cypher_bool{E.is_null(v)}}', 'v => F.v_is_null(False{}, v)', 'is_null_value(v)', ''),
    ('is_not_null_ok', 'v => R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}}', 'v => F.v_is_null(True{}, v)', 'is_not_null_value(v)', ''),
    ('property_ok', 'v => E.property_value(v, name)', 'v => F.v_key(v, name)', 'property_value(v, name)', ' +name: String,'),
]
for name, k, sf, call, extra in UNARY:
    lhs = f'bindv(go(db, u, p, arg), {k})'
    o.append(f'''def {name}(
  {CTX}, +arg: A.CypherExpr,{extra} +s: {MV},
  {hyp('harg', 'arg', 's')}
) -> {claim(lhs, f'F.on1(s, {sf})')}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
      {to_ok('arg', 'v')} : {claim(f'bindv(_, {k})', f'F.on1(Some{{v}}, {sf})')}
      {call}
''')


# IS NULL's second operand (a filler) has a value too
o.append(f'''def filler(s: {MV}, sr: {MV}, -f: A.CypherValue -> {MV}, -got: {EV}, h: {claim('got', 'F.on1(s, f)')}) -> {claim('got', 'F.on1(F.only_first(s, sr), f)')}:
  match sr:
    case None{{}}:
      {{==}}
    case Some{{v}}:
      h
''')

# --- two operands ---------------------------------------------------------------------------
o.append('''# --- two operands -------------------------------------------------------------------------

# a binary operator on its operands' results: the left one first, AND and OR
# short-circuiting on it
def bin(+op: A.CypherBinaryOp, l: R.CypherEval<A.CypherValue>, r: R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  E.binary_left(l, op, lv => R.eval_bind(A.CypherValue, A.CypherValue, r, rv => E.apply_binary(op, lv, rv)))
''')

# (op, spec of two values, value lemma or None for AND/OR)
BIN = [('or', 'F.v_or', None), ('and', 'F.v_and', None), ('xor', 'F.v_xor', 'xor_value')]
BIN += [(o_, 'FS.v_' + o_, 'SP.' + o_ + '_value') for o_ in ('starts_with', 'ends_with', 'contains')]
BIN += [(o_, 'FO.v_' + o_, 'OP.' + o_ + '_value') for o_ in ('lt', 'le', 'gt', 'ge')]
BIN += [(o_, 'FQ.v_' + o_, 'QP.' + o_ + '_value') for o_ in ('eq', 'neq', 'in')]


def spec2(op, vf, x, y):
    return f'F.in_of({x}, {y})' if op == 'in' else f'F.on2({vf}, {x}, {y})'


s = f'''def xor_value(+a: A.CypherValue, +b: A.CypherValue) -> {claim('E.apply_binary(A.binary_xor{}, a, b)', 'F.v_xor(a, b)')}:
  match a:
'''
for pa, ta in pats('x'):
    s += f"    case {pa}:\n      match b:\n" + ''.join(f"        case {pb}:\n          {{==}}\n" for pb, tb in pats('y'))
o.append(s)

for op, vf, lem in BIN:
    OPC = f'A.binary_{op}{{}}'
    rest = f'''def {op}_rest(
  {CTX}, +right: A.CypherExpr, +a: A.CypherValue, +sr: {MV},
  {hyp('hright', 'right', 'sr')}
) -> {claim(f'bin({OPC}, R.eval_ok{{a}}, go(db, u, p, right))', spec2(op, vf, 'Some{a}', 'sr'))}:
  match a:
'''
    for pa, ta in pats('x'):
        rest += f"    case {pa}:\n      match sr:\n        case None{{}}:\n          {{==}}\n        case Some{{+b}}:\n"
        P = lambda bterm, ta=ta: claim(f'bin({OPC}, R.eval_ok{{{ta}}}, _)', spec2(op, vf, f'Some{{{ta}}}', f'Some{{{bterm}}}'))
        if lem is None:
            rest += "          match b:\n"
            for pb, tb in pats('y'):
                rest += f"            case {pb}:\n              {to_ok('right', tb)} : {P(tb)}\n              {{==}}\n"
        else:
            rest += f"          {to_ok('right', 'b')} : {P('b')}\n          {lem}({ta}, b)\n"
    o.append(rest)
    o.append(f'''def {op}_ok(
  {CTX}, +left: A.CypherExpr, +right: A.CypherExpr, +sl: {MV}, +sr: {MV},
  {hyp('hleft', 'left', 'sl')},
  {hyp('hright', 'right', 'sr')}
) -> {claim(f'bin({OPC}, go(db, u, p, left), go(db, u, p, right))', spec2(op, vf, 'sl', 'sr'))}:
  match sl:
    case None{{}}:
      {{==}}
    case Some{{+a}}:
      {to_ok('left', 'a')} : {claim(f'bin({OPC}, _, go(db, u, p, right))', spec2(op, vf, 'Some{a}', 'sr'))}
      {op}_rest(db, u, p, right, a, sr, hright)
''')

# --- e[e'] and slices -------------------------------------------------------------------------
o.append(f'''# --- e[e'] and slices --------------------------------------------------------------------

def ix(rb: {EV}, ri: {EV}) -> {EV}:
  R.eval_bind(A.CypherValue, A.CypherValue, rb, bv => R.eval_bind(A.CypherValue, A.CypherValue, ri, iv => E.apply_index(iv, bv)))

def index_rest({CTX}, +index: A.CypherExpr, +b: A.CypherValue, +si: {MV}, {hyp('hindex', 'index', 'si')}) -> {claim('ix(R.eval_ok{b}, go(db, u, p, index))', 'F.on2(FI.v_index, Some{b}, si)')}:
  match si:
    case None{{}}:
      {{==}}
    case Some{{+i}}:
      {to_ok('index', 'i')} : {claim('ix(R.eval_ok{b}, _)', 'F.on2(FI.v_index, Some{b}, Some{i})')}
      IP.index_value(b, i)

def index_ok({CTX}, +base: A.CypherExpr, +index: A.CypherExpr, +sb: {MV}, +si: {MV}, {hyp('hbase', 'base', 'sb')}, {hyp('hindex', 'index', 'si')}) -> {claim('ix(go(db, u, p, base), go(db, u, p, index))', 'F.on2(FI.v_index, sb, si)')}:
  match sb:
    case None{{}}:
      {{==}}
    case Some{{+b}}:
      {to_ok('base', 'b')} : {claim('ix(_, go(db, u, p, index))', 'F.on2(FI.v_index, Some{b}, si)')}
      index_rest(db, u, p, index, b, si, hindex)
''')
OMIT = '_ => E.slice_omitted()'


def thunk(e):
    return OMIT if e is None else f'_ => E.slice_bound_result(go(db, u, p, {e}))'


def sarg(e):
    return 'Some{None{}}' if e is None else f'F.int_of(s{e})'


def slice_lhs(bterm, s_, t_):
    return f'E.slice_after({bterm}, {s_}, {t_}, {OMIT})'


for S in (None, 'es'):
    for T in (None, 'et'):
        nm = f"slice_{'s' if S else 'n'}{'s' if T else 'n'}"
        exps = [x for x in (S, T) if x]
        params = ''.join(f', +{x}: A.CypherExpr' for x in exps) + f', +sb: {MV}' + ''.join(f', +s{x}: {MV}' for x in exps)
        hyps = ''.join(f", {hyp('h' + x, x, 's' + x)}" for x in exps)
        goal = claim(slice_lhs('go(db, u, p, base)', thunk(S), thunk(T)), f'F.sl(sb, {sarg(S)}, {sarg(T)})')
        body = f"def {nm}({CTX}, +base: A.CypherExpr{params}, {hyp('hbase', 'base', 'sb')}{hyps}) -> {goal}:\n"
        body += "  match sb:\n    case None{}:\n      {==}\n    case Some{+b}:\n"

        def nest(xs, ind, ints):
            if not xs:
                iv = dict(ints)
                order = [(None, 'base', 'b')] + [(x, x, f'A.cypher_integer{{{iv[x]}}}') for x in exps]
                spec = f"F.sl(Some{{b}}, {'Some{None{}}' if not S else f'Some{{Some{{{iv[S]}}}}}'}, {'Some{None{}}' if not T else f'Some{{Some{{{iv[T]}}}}}'})"
                out = ''
                for k_, (x, e, v) in enumerate(order):
                    done = [y for y, _, _ in order[:k_]]

                    def th(y):
                        if y is None:
                            return OMIT
                        if y in done:
                            return f"_ => E.slice_bound_result(R.eval_ok{{A.cypher_integer{{{iv[y]}}}}})"
                        if y == x:
                            return '_ => E.slice_bound_result(_)'
                        return thunk(y)
                    bterm = '_' if x is None else 'R.eval_ok{b}'
                    out += f"{ind}{to_ok(e, v)} : {claim(slice_lhs(bterm, th(S), th(T)), spec)}\n"
                ss = f"Some{{{iv[S]}}}" if S else 'None{}'
                tt = f"Some{{{iv[T]}}}" if T else 'None{}'
                return out + f"{ind}IP.slice_value(b, {ss}, {tt})\n"
            x = xs[0]
            n = 'n' + x
            out = f"{ind}match s{x}:\n{ind}  case None{{}}:\n{ind}    {{==}}\n{ind}  case Some{{+v{x}}}:\n{ind}    match v{x}:\n"
            for p_, t_ in pats('z', False):
                if 'cypher_integer{' in p_:
                    out += f"{ind}      case A.cypher_integer{{+{n}}}:\n" + nest(xs[1:], ind + '        ', ints + [(x, n)])
                else:
                    out += f"{ind}      case {p_}:\n{ind}        {{==}}\n"
            return out
        body += nest(exps, '      ', [])
        o.append(body)

# --- lists, calls, maps ---------------------------------------------------------------------


def list_cases(on_list, ind='        '):
    return ''.join(f"{ind}case {p_}:\n{ind}  " + (on_list if 'cypher_list{' in p_ else "{==}") + "\n" for p_, _ in pats('x', False))


o.append(f'''# --- lists, calls and maps ---------------------------------------------------------------

# the list a rest of items makes, after the items already evaluated (acc, the
# last first)
def list_onto(+acc: List<&2, A.CypherValue>, s: {MV}) -> {MV}:
  match s:
    case None{{}}:
      None{{}}
    case Some{{w}}:
      match w:
        case A.cypher_list{{ws}}:
          Some{{A.cypher_list{{List.reverse.go(&2, A.CypherValue, acc, ws)}}}}
        case +other:
          Some{{other}}

# the entries acc (the last first) put before entries already kept
def put_all(acc: List<&2, A.CypherMapEntry>, +ws: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match acc:
    case Nil{{}}:
      ws
    case a <> rest:
      put_all(rest, E.map_put(a, ws))

def map_onto(+acc: List<&2, A.CypherMapEntry>, s: {MV}) -> {MV}:
  match s:
    case None{{}}:
      None{{}}
    case Some{{w}}:
      match w:
        case A.cypher_map{{ws}}:
          Some{{A.cypher_map{{put_all(acc, ws)}}}}
        case +other:
          Some{{other}}

# the evaluator keeps a map literal's last entries after reversing them
def lw_rev(acc: List<&2, A.CypherMapEntry>, +x: List<&2, A.CypherMapEntry>) -> {{E.map_last_wins(List.reverse.go(&2, A.CypherMapEntry, acc, x)) == put_all(acc, E.map_last_wins(x)) : List<&2, A.CypherMapEntry>}}:
  match acc:
    case Nil{{}}:
      {{==}}
    case +a <> rest:
      lw_rev(rest, a <> x)

def has_eq(+k: String, ps: List<&2, A.CypherMapEntry>) -> {{R.map_has(k, ps) == F.pairs_has(k, ps) : Bool}}:
  match ps:
    case Nil{{}}:
      {{==}}
    case A.cypher_map_entry{{+key, value}} <> rest:
      %has_eq(k, rest) : {{Bool.pick(Bool, String.eq(k, key), True{{}}, R.map_has(k, rest)) == Bool.pick(Bool, String.eq(k, key), True{{}}, _) : Bool}}
      {{==}}

def list_onto_nil(s: {MV}) -> {{list_onto(Nil{{}}, s) == s : {MV}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{w}}:
{vmatch('w', '{==}', '      ')}
def map_onto_nil(s: {MV}) -> {{map_onto(Nil{{}}, s) == s : {MV}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{w}}:
{vmatch('w', '{==}', '      ')}
# one more item value v before the rest x
def cons_onto(+acc: List<&2, A.CypherValue>, +v: A.CypherValue, x: {MV}, +got: {EV}, h: {claim('got', 'list_onto(v <> acc, x)')}) -> {claim('got', 'list_onto(acc, F.v_cons(Some{v}, x))')}:
  match x:
    case None{{}}:
      {{==}}
    case Some{{w}}:
      match w:
{list_cases('h')}
def fn_cons_onto(+name: String, +distinct: Bool, +db: R.CypherDatabase, +acc: List<&2, A.CypherValue>, +v: A.CypherValue, x: {MV}, +got: {EV}, h: {claim('got', 'F.fn_of(name, distinct, db, list_onto(v <> acc, x))')}) -> {claim('got', 'F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(Some{v}, x)))')}:
  match x:
    case None{{}}:
      {{==}}
    case Some{{w}}:
      match w:
{list_cases('h')}
def put_pick(c: Bool, +key: String, +v: A.CypherValue, +acc: List<&2, A.CypherMapEntry>, +ps: List<&2, A.CypherMapEntry>, +got: {EV}, h: {claim('got', 'Some{A.cypher_map{put_all(acc, Bool.pick(List<&2, A.CypherMapEntry>, c, ps, A.cypher_map_entry{key, v} <> ps))}}')}) -> {claim('got', f'map_onto(acc, Bool.pick({MV}, c, Some{{A.cypher_map{{ps}}}}, Some{{A.cypher_map{{A.cypher_map_entry{{key, v}} <> ps}}}}))')}:
  match c:
    case True{{}}:
      h
    case False{{}}:
      h

# one more entry (key, v) before the rest x
def put_onto(+acc: List<&2, A.CypherMapEntry>, +key: String, +v: A.CypherValue, x: {MV}, +got: {EV}, h: {claim('got', 'map_onto(A.cypher_map_entry{key, v} <> acc, x)')}) -> {claim('got', 'map_onto(acc, F.v_put(key, Some{v}, x))')}:
  match x:
    case None{{}}:
      {{==}}
    case Some{{w}}:
      match w:
''' + ''.join(f"        case {p_}:\n          " + (f"%has_eq(key, x0) : {claim('got', f'map_onto(acc, Bool.pick({MV}, _, Some{{A.cypher_map{{x0}}}}, Some{{A.cypher_map{{A.cypher_map_entry{{key, v}} <> x0}}}}))')}\n          put_pick(R.map_has(key, x0), key, v, acc, x0, got, h)" if 'cypher_map{' in p_ else "{==}") + "\n" for p_, _ in pats('x', False)) + f'''
def fn_res(r: {EV}) -> {claim('r', 'F.fn_result(r)')}:
  match r:
    case R.eval_ok{{v}}:
      {{==}}
    case R.eval_error{{error}}:
      {{==}}

# the call itself, once the arguments' values are ws
def fn_call(c: Bool, +u: {ENV}, +name: String, +distinct: Bool, +ws: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> {claim('E.call_or_rand(c, u, name, distinct, ws, db)', f'Bool.pick({MV}, c, None{{}}, F.fn_result(E.apply_function(name, distinct, ws, db)))')}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      fn_res(E.apply_function(name, distinct, ws, db))

# what a pending item's result must be: the value the semantics gives it
def Hyp(+items: Bool, +last: {EV}, +sl: {MV}) -> Type:
  match items:
    case False{{}}:
      {{0n == 0n : Nat}}
    case True{{}}:
      {claim('last', 'sl')}

# what is proved of e: its claim (items False), or, for a list literal, a call
# or a map literal holding its remaining items, the claim of the walk over
# them after the items acc (and the pending result last, of key key)
def Claim(+items: Bool, +e: A.CypherExpr, +acc: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +key: String, +last: {EV}, +sl: {MV}, +db: R.CypherDatabase, +u: {ENV}, +p: {ENV}) -> Type:
  match items:
    case False{{}}:
      Ok(db, u, p, e)
    case True{{}}:
      match e:
        case A.expr_list{{+xs}}:
          {claim('E.eval_go(A.expr_list{xs}, 1n, Nil{}, E.eval_items{acc, last}, db, u, p)', 'list_onto(acc, F.v_cons(sl, F.sem(A.expr_list{xs}, db, u)))')}
        case A.expr_function{{+name, +xs, +distinct}}:
          {claim('E.eval_go(A.expr_function{name, xs, distinct}, 1n, Nil{}, E.eval_items{acc, last}, db, u, p)', 'F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(sl, F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, None{}))))')}
        case A.expr_map{{+xs}}:
          {claim('E.eval_go(A.expr_map{xs}, 1n, Nil{}, E.eval_entries{accm, key, last}, db, u, p)', 'map_onto(accm, F.v_put(key, sl, F.sem(A.expr_map{xs}, db, u)))')}
        case _:
          {{0n == 0n : Nat}}
''')


# --- CASE without an input -------------------------------------------------------------------
o.append(f'''# --- CASE without an input -------------------------------------------------------------

# a branch: its condition's result, then its own or the other branches'
def branch(c: {EV}, t: {EV}, r: {EV}) -> {EV}:
  R.eval_bind(A.CypherValue, A.CypherValue, c, +v => R.eval_bind(Bool, A.CypherValue, E.case_matches(None{{}}, v), m => E.case_next(m, _ => t, _ => r)))

# a CASE without an input is walked as it is evaluated from its start
def case_mode(+db: R.CypherDatabase, +u: {ENV}, +p: {ENV}, branches: List<&2, A.CypherCaseBranch>, fallback: Maybe<&2, A.CypherExpr>) -> {{go(db, u, p, A.expr_case{{None{{}}, branches, fallback}}) == E.eval_go(A.expr_case{{None{{}}, branches, fallback}}, 1n, Nil{{}}, E.eval_case{{None{{}}}}, db, u, p) : {EV}}}:
  match branches:
    case Nil{{}}:
      match fallback:
        case None{{}}:
          {{==}}
        case Some{{other}}:
          {{==}}
    case A.cypher_case_branch{{unused, when, then}} <> rest:
      {{==}}

def branch_ok({CTX}, +when: A.CypherExpr, +then: A.CypherExpr, +r: {EV}, sc: {MV}, st: {MV}, sr: {MV}, {hyp('hwhen', 'when', 'sc').replace('+', '', 1)}, {hyp('hthen', 'then', 'st').replace('+', '', 1)}, hr: {claim('r', 'sr')}) -> {claim('branch(go(db, u, p, when), go(db, u, p, then), r)', 'F.case_of(sc, st, sr)')}:
  match sc:
    case None{{}}:
      {{==}}
''' + ''.join(f"""    case Some{{{pa}}}:
      match st:
        case None{{}}:
          {{==}}
        case Some{{+t}}:
          match sr:
            case None{{}}:
              {{==}}
            case Some{{+w}}:
""" + (f"""              {to_ok('when', ta)} : {claim('branch(_, go(db, u, p, then), r)', f'F.case_of(Some{{{ta}}}, Some{{t}}, Some{{w}})')}
              {'hthen' if 'True' in ta else 'hr'}
""" if ta in ('A.cypher_bool{True{}}', 'A.cypher_bool{False{}}', 'A.cypher_null{}') else '              {==}\n') for pa, ta in pats('x')))


# --- sound_go -------------------------------------------------------------------------------
def REC(e):
    return f'sound_go({e}, False{{}}, Nil{{}}, Nil{{}}, "", R.eval_ok{{A.cypher_null{{}}}}, None{{}}, {{==}}, db, u, p)'


def mode(ind, false_leaf, true_leaf='{==}'):
    def put(t, i2):
        return ''.join(i2 + l + '\n' for l in t.rstrip('\n').split('\n'))
    return f"{ind}match items:\n{ind}  case False{{}}:\n" + put(false_leaf, ind + '    ') + f"{ind}  case True{{}}:\n" + put(true_leaf, ind + '    ')


body = {}
body['expr_variable'] = mode('      ', 'var_ok(name, u)')
b = '      match op:\n'
for op_, leaf in [('not', f"not_ok(db, u, p, arg, F.sem(arg, db, u), {REC('arg')})"), ('plus', '{==}'), ('minus', '{==}')]:
    b += f'        case A.unary_{op_}{{}}:\n' + mode('          ', leaf)
body['expr_unary'] = b
body['expr_property'] = mode('      ', f"property_ok(db, u, p, base, name, F.sem(base, db, u), {REC('base')})")
body['expr_index'] = mode('      ', f"index_ok(db, u, p, base, index, F.sem(base, db, u), F.sem(index, db, u), {REC('base')}, {REC('index')})")
binops = ['or', 'xor', 'and', 'eq', 'neq', 'lt', 'le', 'gt', 'ge', 'in', 'starts_with', 'ends_with', 'contains',
          'add', 'sub', 'mul', 'div', 'mod', 'pow', 'is_null', 'is_not_null']
b = '      match op:\n'
for op_ in binops:
    b += f'        case A.binary_{op_}{{}}:\n'
    if op_ in [x[0] for x in BIN]:
        leaf = f"{op_}_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), {REC('left')}, {REC('right')})"
    elif op_ in ('is_null', 'is_not_null'):
        neg = 'False{}' if op_ == 'is_null' else 'True{}'
        leaf = f"filler(F.sem(left, db, u), F.sem(right, db, u), v => F.v_is_null({neg}, v), go(db, u, p, A.expr_binary{{A.binary_{op_}{{}}, left, right}}), {op_}_ok(db, u, p, left, F.sem(left, db, u), {REC('left')}))"
    else:
        leaf = '{==}'
    b += mode('          ', leaf)
body['expr_binary'] = b
b = '      match start:\n'
for S in (False, True):
    b += "        case " + ("Some{+es}" if S else "None{}") + ":\n          match stop:\n"
    for T in (False, True):
        nm = f"slice_{'s' if S else 'n'}{'s' if T else 'n'}"
        args = ''.join([', es' if S else '', ', et' if T else '']) + ', F.sem(base, db, u)' + ''.join([', F.sem(es, db, u)' if S else '', ', F.sem(et, db, u)' if T else ''])
        hs = ''.join([', ' + REC('es') if S else '', ', ' + REC('et') if T else ''])
        leaf = f"{nm}(db, u, p, base{args}, {REC('base')}{hs})"
        b += ("            case " + ("Some{+et}" if T else "None{}") + ":\n              match step:\n                case None{}:\n"
              + mode('                  ', leaf) + "                case Some{x}:\n" + mode('                  ', '{==}'))
body['expr_slice'] = b


def first_item(kind):
    """the claim of a list literal / call / map literal from its first item on"""
    if kind == 'list':
        rest_e, sr, st = 'A.expr_list{rest}', 'F.sem(A.expr_list{rest}, db, u)', 'E.eval_items{Nil{}, go(db, u, p, item)}'
        ctx = '_'
        nil = 'list_onto_nil(F.v_cons(F.sem(item, db, u), %s))' % sr
        ih = f"sound_go({rest_e}, True{{}}, Nil{{}}, Nil{{}}, \"\", go(db, u, p, item), F.sem(item, db, u), {REC('item')}, db, u, p)"
    elif kind == 'fn':
        rest_e = 'A.expr_function{name, rest, distinct}'
        sr, st = 'F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{})', 'E.eval_items{Nil{}, go(db, u, p, item)}'
        ctx = 'F.fn_of(name, distinct, db, _)'
        nil = 'list_onto_nil(F.v_cons(F.sem(item, db, u), %s))' % sr
        ih = f"sound_go({rest_e}, True{{}}, Nil{{}}, Nil{{}}, \"\", go(db, u, p, item), F.sem(item, db, u), {REC('item')}, db, u, p)"
    else:
        rest_e, sr, st = 'A.expr_map{rest}', 'F.sem(A.expr_map{rest}, db, u)', 'E.eval_entries{Nil{}, key2, go(db, u, p, item)}'
        ctx = '_'
        nil = 'map_onto_nil(F.v_put(key2, F.sem(item, db, u), %s))' % sr
        ih = f"sound_go({rest_e}, True{{}}, Nil{{}}, Nil{{}}, key2, go(db, u, p, item), F.sem(item, db, u), {REC('item')}, db, u, p)"
    lhs = f'E.eval_go({rest_e}, 1n, Nil{{}}, {st}, db, u, p)'
    return f"%{nil} : {claim(lhs, ctx)}\n{ih}"


def items_true(kind):
    """Claim's items mode for a list literal / call / map literal with xs split"""
    con = {'list': 'A.expr_list{%s}', 'fn': 'A.expr_function{name, %s, distinct}', 'map': 'A.expr_map{%s}'}[kind]

    def md(last_):
        return f'E.eval_entries{{accm, key, {last_}}}' if kind == 'map' else f'E.eval_items{{acc, {last_}}}'

    def spec(xs, s_):
        if kind == 'list':
            return f'list_onto(acc, F.v_cons({s_}, F.sem(A.expr_list{{{xs}}}, db, u)))'
        if kind == 'fn':
            return f'F.fn_of(name, distinct, db, list_onto(acc, F.v_cons({s_}, F.sem_go(A.expr_function{{name, {xs}, distinct}}, True{{}}, db, u, None{{}}))))'
        return f'map_onto(accm, F.v_put(key, {s_}, F.sem(A.expr_map{{{xs}}}, db, u)))'

    def lhs(xs, last_):
        return f'E.eval_go({con % xs}, 1n, Nil{{}}, {md(last_)}, db, u, p)'
    rw = lambda xs: f"%Equal.sym({EV}, last, R.eval_ok{{v}}, h) : {claim(lhs(xs, '_'), spec(xs, 'Some{v}'))}"
    nil = f"match sl:\n  case None{{}}:\n    {{==}}\n  case Some{{+v}}:\n    {rw('Nil{}')}\n"
    if kind == 'map':
        ent = 'A.cypher_map_entry{key, v}'
        CME = 'List<&2, A.CypherMapEntry>'
        nil += (f"    %Equal.sym({CME}, E.map_last_wins(List.reverse.go(&2, A.CypherMapEntry, accm, [{ent}])), put_all(accm, E.map_last_wins([{ent}])), lw_rev(accm, [{ent}])) : "
                + claim('R.eval_ok{A.cypher_map{_}}', spec('Nil{}', 'Some{v}')) + "\n")
    if kind == 'fn':
        rv = 'List.reverse(&2, A.CypherValue, v <> acc)'
        nil += f"    fn_call(E.is_rand_call(name, {rv}), u, name, distinct, {rv}, db)\n"
    else:
        nil += "    {==}\n"
    if kind == 'map':
        xs = 'A.cypher_map_entry_expr{key2, item} <> rest'
        nxt = 'E.eval_go(A.expr_map{rest}, 1n, Nil{}, E.eval_entries{A.cypher_map_entry{key, v} <> accm, key2, go(db, u, p, item)}, db, u, p)'
        ih = f"sound_go(A.expr_map{{rest}}, True{{}}, Nil{{}}, A.cypher_map_entry{{key, v}} <> accm, key2, go(db, u, p, item), F.sem(item, db, u), {REC('item')}, db, u, p)"
        fin = f"put_onto(accm, key, v, F.v_put(key2, F.sem(item, db, u), F.sem(A.expr_map{{rest}}, db, u)), {nxt}, {ih})"
    elif kind == 'list':
        xs = 'item <> rest'
        nxt = 'E.eval_go(A.expr_list{rest}, 1n, Nil{}, E.eval_items{v <> acc, go(db, u, p, item)}, db, u, p)'
        ih = f"sound_go(A.expr_list{{rest}}, True{{}}, v <> acc, Nil{{}}, \"\", go(db, u, p, item), F.sem(item, db, u), {REC('item')}, db, u, p)"
        fin = f"cons_onto(acc, v, F.v_cons(F.sem(item, db, u), F.sem(A.expr_list{{rest}}, db, u)), {nxt}, {ih})"
    else:
        xs = 'item <> rest'
        nxt = 'E.eval_go(A.expr_function{name, rest, distinct}, 1n, Nil{}, E.eval_items{v <> acc, go(db, u, p, item)}, db, u, p)'
        ih = f"sound_go(A.expr_function{{name, rest, distinct}}, True{{}}, v <> acc, Nil{{}}, \"\", go(db, u, p, item), F.sem(item, db, u), {REC('item')}, db, u, p)"
        fin = f"fn_cons_onto(name, distinct, db, acc, v, F.v_cons(F.sem(item, db, u), F.sem_go(A.expr_function{{name, rest, distinct}}, True{{}}, db, u, None{{}})), {nxt}, {ih})"
    cons = f"match sl:\n  case None{{}}:\n    {{==}}\n  case Some{{+v}}:\n    {rw(xs)}\n    {fin}\n"
    return nil, cons


def walk(kind):
    nil_t, cons_t = items_true(kind)
    nil_f = 'fn_call(E.is_rand_call(name, Nil{}), u, name, distinct, Nil{}, db)' if kind == 'fn' else '{==}'
    pat = 'A.cypher_map_entry_expr{+key2, +item} <> +rest' if kind == 'map' else '+item <> +rest'
    return ("      match xs:\n        case Nil{}:\n" + mode('          ', nil_f, nil_t)
            + f"        case {pat}:\n" + mode('          ', first_item(kind), cons_t))


body['expr_list'] = walk('list')
body['expr_function'] = walk('fn')
body['expr_map'] = walk('map')

b = """      match input:
        case Some{x}:
""" + mode('          ', '{==}') + """        case None{}:
          match branches:
            case Nil{}:
              match fallback:
                case None{}:
""" + mode('                  ', '{==}') + """                case Some{+other}:
""" + mode('                  ', REC('other')) + """            case A.cypher_case_branch{copy, +when, +then} <> +rest:
              match copy:
                case Some{x}:
""" + mode('                  ', '{==}') + """                case None{}:
"""
REST = 'A.expr_case{None{}, rest, fallback}'
b += mode('                  ', f"""%case_mode(db, u, p, rest, fallback) : {claim('branch(go(db, u, p, when), go(db, u, p, then), _)', f'F.case_of(F.sem(when, db, u), F.sem(then, db, u), F.sem({REST}, db, u))')}
branch_ok(db, u, p, when, then, go(db, u, p, {REST}), F.sem(when, db, u), F.sem(then, db, u), F.sem({REST}, db, u), {REC('when')}, {REC('then')}, {REC(REST)})""")
body['expr_case'] = b

exprs = [('expr_literal', ['value']), ('expr_variable', ['name']), ('expr_parameter', ['name']), ('expr_property', ['base', 'name']),
         ('expr_label_test', ['base', 'label']), ('expr_index', ['base', 'index']), ('expr_slice', ['base', 'start', 'stop', 'step']),
         ('expr_unary', ['op', 'arg']), ('expr_binary', ['op', 'left', 'right']), ('expr_function', ['name', 'xs', 'distinct']),
         ('expr_case', ['input', 'branches', 'fallback']), ('expr_list', ['xs']), ('expr_map', ['xs']),
         ('expr_list_comprehension', ['variable', 'list', 'where_expr', 'projection']), ('expr_pattern', ['pattern']),
         ('expr_count_star', []), ('expr_star', []), ('expr_all', []), ('expr_quantifier', ['kind', 'variable', 'list', 'where_expr']),
         ('expr_exists', ['pattern']), ('expr_exists_subquery', ['tokens']), ('expr_count_subquery', ['tokens']),
         ('expr_pattern_comprehension', ['variable', 'pattern', 'where_expr', 'projection']),
         ('expr_reduce', ['accumulator', 'init', 'variable', 'list', 'expression'])]
plus = {'expr_case': ['fallback'], 'expr_index': ['base', 'index'], 'expr_slice': ['base'], 'expr_function': ['name', 'distinct'],
        'expr_variable': ['name'], 'expr_unary': ['arg'], 'expr_binary': ['left', 'right'], 'expr_property': ['base', 'name']}
s = f'''# --- every expression ------------------------------------------------------------------

def sound_go(e: A.CypherExpr, items: Bool, +acc: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +key: String, +last: {EV}, +sl: {MV}, h: Hyp(items, last, sl), +db: R.CypherDatabase, +u: {ENV}, +p: {ENV}) -> Claim(items, e, acc, accm, key, last, sl, db, u, p):
  match e:
'''
for n, fs in exprs:
    ff = ', '.join(('+' if x in plus.get(n, []) else '') + x for x in fs)
    s += f"    case A.{n}{{{ff}}}:\n" + body.get(n, mode('      ', '{==}'))
o.append(s)
o.append(f'''def L.sound(e, db, u, params):
  sound_go(e, False{{}}, Nil{{}}, Nil{{}}, "", R.eval_ok{{A.cypher_null{{}}}}, None{{}}, {{==}}, db, u, params)

def L.sound_default(e, db, u, params):
  sound_go(e, False{{}}, Nil{{}}, Nil{{}}, "", R.eval_ok{{A.cypher_null{{}}}}, None{{}}, {{==}}, db, u, params)
''')

path = sys.argv[1]
text = open(path).read()
text = text[:text.index('# --- generated')]
open(path, 'w').write(text + '\n'.join(o))
