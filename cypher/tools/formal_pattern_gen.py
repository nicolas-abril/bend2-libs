"""Writes FormalPatternProof.bend, the proof of FormalPatternLaws.bend.

    python3 cypher/tools/formal_pattern_gen.py cypher/FormalPatternProof.bend

Le(s, t) says that t has every value s has. For each construct of the language,
mono_K says that its rule respects Le, operand by operand; three inductions on
the expression use them:
  rewritten: V(e) is kept by the expression PatternExprEval.subst_go makes of e
             (its patterns replaced by literals), read without patterns;
  bare:      V(e) is kept by e itself read without patterns, if e holds none;
  extends:   V(e) has every value the semantics without patterns gives e.
The evaluator then evaluates that expression with ExprEval, for which
FormalLaws.sound is the law. Check with `bend cypher/FormalPatternProof.bend`
(add --verdict for the kernel).
"""
import sys

E = 'A.CypherExpr'
MV = 'Maybe<&2, A.CypherValue>'
ME = f'Maybe<&2, {E}>'
EM = f'R.CypherEval<{ME}>'
LME = f'List<&2, {ME}>'
MLME = f'Maybe<&2, {LME}>'
ENV = 'List<&2, R.CypherBinding>'
EV = 'R.CypherEval<A.CypherValue>'
W = 'Maybe<&2, Maybe<&2, W.W64>>'
HOOK = '~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>'
CTX = f'+db: R.CypherDatabase, +u: {ENV}, +p: {ENV}'
DU = f'+db: R.CypherDatabase, +u: {ENV}'

VALS = [('cypher_null', 0), ('cypher_bool', 1), ('cypher_integer', 1), ('cypher_float', 1),
        ('cypher_string', 1), ('cypher_bytes', 1), ('cypher_date', 1), ('cypher_time', 2),
        ('cypher_local_time', 1), ('cypher_local_datetime', 2), ('cypher_datetime', 4),
        ('cypher_duration', 1), ('cypher_point', 1), ('cypher_list', 1), ('cypher_map', 1),
        ('cypher_node', 1), ('cypher_relationship', 1), ('cypher_path', 1)]
VPATS = []
for n, k in VALS:
    if n == 'cypher_bool':
        VPATS += ['A.cypher_bool{True{}}', 'A.cypher_bool{False{}}']
    else:
        VPATS.append(f"A.{n}{{{', '.join('+x%d' % i for i in range(k))}}}")
OPS = ['or', 'xor', 'and', 'eq', 'neq', 'lt', 'le', 'gt', 'ge', 'in', 'starts_with', 'ends_with', 'contains',
       'add', 'sub', 'mul', 'div', 'mod', 'pow', 'is_null', 'is_not_null']
EXPRS = [('expr_literal', ['value']), ('expr_variable', ['name']), ('expr_parameter', ['name']), ('expr_property', ['base', 'name']),
         ('expr_label_test', ['base', 'label']), ('expr_index', ['base', 'index']), ('expr_slice', ['base', 'start', 'stop', 'step']),
         ('expr_unary', ['op', 'arg']), ('expr_binary', ['op', 'left', 'right']), ('expr_function', ['name', 'xs', 'distinct']),
         ('expr_case', ['input', 'branches', 'fallback']), ('expr_list', ['xs']), ('expr_map', ['xs']),
         ('expr_list_comprehension', ['variable', 'list', 'where_expr', 'projection']), ('expr_pattern', ['pattern']),
         ('expr_count_star', []), ('expr_star', []), ('expr_all', []), ('expr_quantifier', ['kind', 'variable', 'list', 'where_expr']),
         ('expr_exists', ['pattern']), ('expr_exists_subquery', ['tokens']), ('expr_count_subquery', ['tokens']),
         ('expr_pattern_comprehension', ['variable', 'pattern', 'where_expr', 'projection']),
         ('expr_reduce', ['accumulator', 'init', 'variable', 'list', 'expression'])]

o = []


def ind(text, n):
    return ''.join(' ' * n + l + '\n' for l in text.rstrip('\n').split('\n'))


def match(var, cases):
    """match text from [(pattern, body)]"""
    return f'match {var}:\n' + ''.join(f'  case {p}:\n' + ind(b, 4) for p, b in cases)


def define(head, body):
    o.append(f'def {head}:\n' + ind(body, 2))


def le(s, t):
    return f'{{{t} == F.either({s}, {t}) : {MV}}}'


def sem(e):
    return f'F.sem({e}, db, u)'


def V(e, pats='Some{p}', args='False{}'):
    return f'F.sem_go({e}, {args}, db, u, {pats})'


def none_absurd(x, y):
    """a proof of {x == y : MV} from h: {None == Some v}"""
    return lambda v, h: f'absurd({v}, {x}, {y}, {h})'


o.append(f'''# The proof of FormalPatternLaws.bend's laws, written by
# tools/formal_pattern_gen.py: see there for its plan.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Word64.bend as W
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./PatternExprEval.bend as PX
import ./Formal.bend as F
import ./FormalIndex.bend as FI
import ./FormalLaws.bend as L
import ./FormalProof.bend as P
import ./FormalPatternLaws.bend as PL

# --- t has every value s has: {{t == either(s, t)}} -------------------------------------

def same(m: {MV}) -> {le('m', 'm')}:
  match m:
    case None{{}}:
      {{==}}
    case Some{{v}}:
      {{==}}

def choose(m: {MV}, x: {MV}, y: {MV}) -> {MV}:
  match m:
    case None{{}}:
      x
    case Some{{v}}:
      y

def absurd(-v: A.CypherValue, -x: {MV}, -y: {MV}, h: {{None{{}} == Some{{v}} : {MV}}}) -> {{x == y : {MV}}}:
  Equal.cong({MV}, {MV}, m => choose(m, x, y), None{{}}, Some{{v}}, h)

# what has no value keeps none
def none_of(s: {MV}, h: {le('s', 'None{}')}) -> {{s == None{{}} : {MV}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
      absurd(v, Some{{v}}, None{{}}, h)
''')

# --- mono_K ----------------------------------------------------------------------------------
o.append('# --- each rule keeps the values its operands keep ----------------------------------------\n')


def rw(t, v, h, goal_with_hole, T=MV):
    """replaces t by v in the goal, given h: {t == v}"""
    return f'%Equal.sym({T}, {t}, {v}, {h}) : {goal_with_hole}'


def mono(name, extra, K, n, nones=None):
    """K(s1..sn) <= K(t1..tn); nones[i]: proof text of K(Some.., None at i, rest) == None where it
    does not compute (default {==})"""
    ps = ''.join(f', +s{i}: {MV}, +t{i}: {MV}' for i in range(1, n + 1)) + ''.join(f", h{i}: {le(f's{i}', f't{i}')}" for i in range(1, n + 1))
    ts = [f't{i}' for i in range(1, n + 1)]

    def go(i):
        done = [f'Some{{v{j}}}' for j in range(1, i)]
        if i > n:
            out = ''
            for j in range(1, n + 1):
                hole = [f'Some{{v{k}}}' for k in range(1, j)] + ['_'] + ts[j:]
                out += rw(f't{j}', f'Some{{v{j}}}', f'h{j}', f"{{{K(*hole)} == F.either({K(*done)}, {K(*hole)}) : {MV}}}") + '\n'
            return out + f'same({K(*done)})'
        nothing = '{==}'
        if nones and nones.get(i):
            rest = [f's{k}' for k in range(i + 1, n + 1)]
            nothing = (f"%Equal.sym({MV}, {K(*done, 'None{}', *rest)}, None{{}}, {nones[i](done, rest)}) : "
                       f"{{{K(*ts)} == F.either(_, {K(*ts)}) : {MV}}}\n{{==}}")
        return match(f's{i}', [('None{}', nothing), (f'Some{{+v{i}}}', go(i + 1))])
    define(f"{name}({(extra + ps).lstrip(', ')}) -> {le(K(*[f's{i}' for i in range(1, n + 1)]), K(*ts))}", go(1))


mono('mono_not', '', lambda a: f'F.on1({a}, F.v_not)', 1)
mono('mono_key', '+name: String', lambda a: f'F.on1({a}, v => F.v_key(v, name))', 1)
mono('mono_index', '', lambda a, b: f'F.on2(FI.v_index, {a}, {b})', 2)
mono('mono_cons', '', lambda a, b: f'F.v_cons({a}, {b})', 2)
mono('mono_put', '+key: String', lambda a, b: f'F.v_put(key, {a}, {b})', 2)
mono('mono_call', '+name: String, +distinct: Bool, +db: R.CypherDatabase', lambda a: f'F.fn_of(name, distinct, db, {a})', 1)

# slices: sl(base, start, stop), each bound omitted or given
for S in (0, 1):
    for T in (0, 1):
        def K(b, *xs, S=S, T=T):
            xs = list(xs)
            s_ = f'F.int_of({xs.pop(0)})' if S else 'Some{None{}}'
            t_ = f'F.int_of({xs.pop(0)})' if T else 'Some{None{}}'
            return f'F.sl({b}, {s_}, {t_})'
        # a bound that is not an integer has no value, so it is split further where it comes first
        if S and T:
            nn = {3: lambda done, rest: f"slice_none({', '.join(x[5:-1] for x in done)})"}
            o.append(f'''def slice_none(+b: A.CypherValue, +s: A.CypherValue) -> {{F.sl(Some{{b}}, F.int_of(Some{{s}}), F.int_of(None{{}})) == None{{}} : {MV}}}:
''' + ind(match('s', [(v, '{==}') for v in VPATS]), 2))
        else:
            nn = None
        mono(f"mono_slice_{'sn'[1 - S]}{'sn'[1 - T]}", '', K, 1 + S + T, nn)

# binary operators
define(f'binary_none1(op: A.CypherBinaryOp, b: {MV}) -> {{F.binary_of(op, None{{}}, b) == None{{}} : {MV}}}',
       match('op', [(f'A.binary_{x}{{}}', match('b', [('None{}', '{==}'), ('Some{v}', '{==}')])) for x in OPS]))
define(f'binary_none2(op: A.CypherBinaryOp, a: {MV}) -> {{F.binary_of(op, a, None{{}}) == None{{}} : {MV}}}',
       match('op', [(f'A.binary_{x}{{}}', match('a', [('None{}', '{==}'), ('Some{v}', '{==}')])) for x in OPS]))
mono('mono_binary', '+op: A.CypherBinaryOp', lambda a, b: f'F.binary_of(op, {a}, {b})', 2,
     {1: lambda d, r: f'binary_none1(op, {r[0]})', 2: lambda d, r: f'binary_none2(op, {d[0]})'})

# CASE
define(f'case_none2(+c: A.CypherValue, r: {MV}) -> {{F.case_of(Some{{c}}, None{{}}, r) == None{{}} : {MV}}}',
       match('c', [(v, '{==}') for v in VPATS]))
define(f'case_none3(+c: A.CypherValue, +t: A.CypherValue) -> {{F.case_of(Some{{c}}, Some{{t}}, None{{}}) == None{{}} : {MV}}}',
       match('c', [(v, '{==}') for v in VPATS]))
mono('mono_case', '', lambda a, b, c: f'F.case_of({a}, {b}, {c})', 3,
     {2: lambda d, r: f'case_none2(v1, {r[0]})', 3: lambda d, r: 'case_none3(v1, v2)'})

# a call's own value from its arguments' values, read as a list literal's
o.append(f'''# a call's arguments' values are those of a list literal of them
def args_list(+name: String, +distinct: Bool, xs: List<&2, {E}>, {DU}) -> {{F.sem_go(A.expr_function{{name, xs, distinct}}, True{{}}, db, u, None{{}}) == F.sem(A.expr_list{{xs}}, db, u) : {MV}}}:
  match xs:
    case Nil{{}}:
      {{==}}
    case +x <> +rest:
      %args_list(name, distinct, rest, db, u) : {{F.v_cons(F.sem(x, db, u), F.sem_go(A.expr_function{{name, rest, distinct}}, True{{}}, db, u, None{{}})) == F.v_cons(F.sem(x, db, u), _) : {MV}}}
      {{==}}

def call_value(+name: String, +distinct: Bool, +xs: List<&2, {E}>, {DU}, +pats: Maybe<&2, {ENV}>) -> {{F.sem_go(A.expr_function{{name, xs, distinct}}, False{{}}, db, u, pats) == F.fn_of(name, distinct, db, F.sem_go(A.expr_function{{name, xs, distinct}}, True{{}}, db, u, pats)) : {MV}}}:
  match xs:
    case Nil{{}}:
      {{==}}
    case x <> rest:
      {{==}}
''')

# --- the rewriting ------------------------------------------------------------------------------
o.append(f'''# --- the rewriting: what subst_go answers for an expression -----------------------------

def rewrite({HOOK}, +m: {ME}, db: R.CypherDatabase, u: {ENV}, p: {ENV}) -> {EM}:
  PX.subst_go(~hook, m, 1n, Nil{{}}, m, PX.subst_walk{{Nil{{}}}}, PX.subst_context{{db, u, p}})

# the value of the expression e becomes (None{{}}: e as it is), read without patterns
def val(r: {EM}, e: {E}, db: R.CypherDatabase, u: {ENV}) -> {MV}:
  match r:
    case R.eval_error{{error}}:
      None{{}}
    case R.eval_ok{{new}}:
      F.sem(PX.replaced(new, e), db, u)

# a pattern becomes the literal of its truth
def pattern_val(m: R.CypherEval<List<&2, {ENV}>>, +e: {E}, {DU}) -> {le('F.has_match_in(m)', f'val(PX.subst_literal(R.eval_bind(List<&2, {ENV}>, A.CypherValue, m, rows => R.eval_ok{{PX.matches_bool(rows)}})), e, db, u)')}:
  match m:
    case R.eval_error{{error}}:
      {{==}}
    case R.eval_ok{{rows}}:
      match rows:
        case Nil{{}}:
          {{==}}
        case row <> rest:
          {{==}}

# the children's answers together: the new children, if none is an error
def both(r: {EM}, m: {MLME}) -> {MLME}:
  match r:
    case R.eval_error{{error}}:
      None{{}}
    case R.eval_ok{{new}}:
      match m:
        case None{{}}:
          None{{}}
        case Some{{more}}:
          Some{{new <> more}}

def together(rs: List<&2, {EM}>) -> {MLME}:
  match rs:
    case Nil{{}}:
      Some{{Nil{{}}}}
    case r <> rest:
      both(r, together(rest))

# an expression's value once its children are those (new: the first ones, the last first)
def with_children(+e: {E}, +new: {LME}, m: {MLME}, db: R.CypherDatabase, u: {ENV}) -> {MV}:
  match m:
    case None{{}}:
      None{{}}
    case Some{{us}}:
      F.sem(PX.expr_replacing(e, List.reverse.go(&2, {ME}, new, us)), db, u)

def with_first(+e: {E}, +new: {LME}, +child: {ME}, m: {MLME}, {DU}) -> {{with_children(e, child <> new, m, db, u) == with_children(e, new, both(R.eval_ok{{child}}, m), db, u) : {MV}}}:
  match m:
    case None{{}}:
      {{==}}
    case Some{{us}}:
      {{==}}

def rebuilt_val(+e: {E}, rs: List<&2, {EM}>, +new: {LME}, {DU}) -> {{val(PX.subst_rebuilt(Some{{e}}, rs, new), e, db, u) == with_children(e, new, together(rs), db, u) : {MV}}}:
  match rs:
    case Nil{{}}:
      {{==}}
    case R.eval_error{{error}} <> rest:
      {{==}}
    case R.eval_ok{{+child}} <> +rest:
      Equal.trans({MV}, val(PX.subst_rebuilt(Some{{e}}, rest, child <> new), e, db, u), with_children(e, child <> new, together(rest), db, u), with_children(e, new, both(R.eval_ok{{child}}, together(rest)), db, u), rebuilt_val(e, rest, child <> new, db, u), with_first(e, new, child, together(rest), db, u))
''')


def kids(name, T, cases):
    define(f'{name}({HOOK}, xs: {T}, {CTX}) -> List<&2, {EM}>', match('xs', [('Nil{}', 'Nil{}')] + cases))


def RW(m):
    return f'rewrite(~hook, {m}, db, u, p)'


kids('item_kids', f'List<&2, {E}>', [('+x <> rest', f"{RW('Some{x}')} <> item_kids(~hook, rest, db, u, p)")])
kids('entry_kids', 'List<&2, A.CypherMapEntryExpr>', [('A.cypher_map_entry_expr{key, +x} <> rest', f"{RW('Some{x}')} <> entry_kids(~hook, rest, db, u, p)")])
kids('branch_kids', 'List<&2, A.CypherCaseBranch>', [('A.cypher_case_branch{+copy, +when, +then} <> rest', f"{RW('copy')} <> {RW('Some{when}')} <> {RW('Some{then}')} <> branch_kids(~hook, rest, db, u, p)")])


def walk(name, extra, T, con, turn, kid, cases, final):
    """subst_go over the children left equals the rebuilding from all of them"""
    lhs = f'PX.subst_go(~hook, Some{{{con("xs")}}}, {turn}, Nil{{}}, whole, PX.subst_walk{{done}}, PX.subst_context{{db, u, p}})'
    rhs = final(f'List.reverse.go(&2, {EM}, done, {kid}(~hook, xs, db, u, p))')
    define(f'{name}({HOOK}, {extra}xs: {T}, +whole: {ME}, +done: List<&2, {EM}>, {CTX}) -> {{{lhs} == {rhs} : {EM}}}',
           match('xs', [('Nil{}', '{==}')] + cases))


plain = lambda ks: f'PX.subst_rebuilt(whole, {ks}, Nil{{}})'
walk('list_walk', '', f'List<&2, {E}>', lambda xs: f'A.expr_list{{{xs}}}', '1n', 'item_kids',
     [('+x <> rest', f"list_walk(~hook, rest, whole, {RW('Some{x}')} <> done, db, u, p)")], plain)
walk('call_walk', '+name: String, +distinct: Bool, ', f'List<&2, {E}>', lambda xs: f'A.expr_function{{name, {xs}, distinct}}', '0n', 'item_kids',
     [('+x <> rest', f"call_walk(~hook, name, distinct, rest, whole, {RW('Some{x}')} <> done, db, u, p)")], plain)
walk('map_walk', '', 'List<&2, A.CypherMapEntryExpr>', lambda xs: f'A.expr_map{{{xs}}}', '1n', 'entry_kids',
     [('A.cypher_map_entry_expr{key, +x} <> rest', f"map_walk(~hook, rest, whole, {RW('Some{x}')} <> done, db, u, p)")], plain)
walk('case_walk', f'+input: {ME}, +fallback: {ME}, ', 'List<&2, A.CypherCaseBranch>', lambda xs: f'A.expr_case{{input, {xs}, fallback}}', '1n', 'branch_kids',
     [('A.cypher_case_branch{+copy, +when, +then} <> rest', f"case_walk(~hook, input, fallback, rest, whole, {RW('Some{then}')} <> {RW('Some{when}')} <> {RW('copy')} <> done, db, u, p)")],
     lambda ks: f"PX.subst_rebuilt(whole, {RW('input')} <> {RW('fallback')} <> {ks}, Nil{{}})")


# a construct of the language with a fixed number of children: (name, extra params, children,
# expression of children, its rewritten children, rule of their values, mono call)
def fixed(name, extra, es, con, ruleK, monocall, rs_text):
    n = len(es)
    ps = extra + ''.join(f', +{e}: {E}, r{i}: {EM}, +s{i}: {MV}' for i, e in enumerate(es, 1))
    hs = ''.join(f", h{i}: {le(f's{i}', f'val(r{i}, {e}, db, u)')}" for i, e in enumerate(es, 1))
    ss = [f's{i}' for i in range(1, n + 1)]

    def goal(rs, spec):
        v = f'val(PX.subst_rebuilt(Some{{{con}}}, {rs_text(rs)}, Nil{{}}), {con}, db, u)'
        return f'{{{v} == F.either({spec}, {v}) : {MV}}}'

    def go(i, rs):
        if i > n:
            news = [f'PX.replaced(c{j}, {e})' for j, e in enumerate(es, 1)]
            body = monocall([x for j in range(1, n + 1) for x in (f's{j}', sem(news[j - 1]))] + [f'h{j}' for j in range(1, n + 1)])
            return body
        left = [f'R.eval_ok{{c{j}}}' for j in range(1, i)]
        more = [f'r{j}' for j in range(i + 1, n + 1)]
        # an error: the operand has no value, so neither has the whole
        hole = ss[:i - 1] + ['_'] + ss[i:]
        none = ss[:i - 1] + ['None{}'] + ss[i:]
        err = goal(left + ['R.eval_error{error}'] + more, ruleK(*hole))
        errb = f'%Equal.sym({MV}, s{i}, None{{}}, none_of(s{i}, h{i})) : {err}\n'
        args = ([extra.split(':')[0].lstrip('+')] if extra else []) + ss[:i - 1] + ss[i:]
        errb += f"%Equal.sym({MV}, {ruleK(*none)}, None{{}}, {name}_none{i}({', '.join(args)})) : {{None{{}} == F.either(_, None{{}}) : {MV}}}\n{{==}}"
        return match(f'r{i}', [('R.eval_error{error}', errb), (f'R.eval_ok{{+c{i}}}', go(i + 1, rs))])
    for i in range(1, n + 1) if name != 'binary' else []:
        others = [j for j in range(1, n + 1) if j != i]
        none = [f's{j}' if j != i else 'None{}' for j in range(1, n + 1)]

        def split(js):
            if not js:
                return '{==}'
            inner = split(js[1:])
            if 'slice' in name and js[0] > 1:
                inner = match('v', [(v, split(js[1:])) for v in VPATS])
            return match(f's{js[0]}', [('None{}', split(js[1:])), ('Some{v}', inner)])
        body = split(others)
        params = ', '.join(([extra] if extra else []) + [f's{j}: {MV}' for j in others])
        define(f"{name}_none{i}({params}) -> {{{ruleK(*none)} == None{{}} : {MV}}}", body)
    define(f"{name}_val({DU}, {(ps + hs).lstrip(', ')}) -> {goal([f'r{i}' for i in range(1, n + 1)], ruleK(*ss))}", go(1, []))


L_ = lambda rs: '[' + ', '.join(rs) + ']'
fixed('not', '', ['arg'], 'A.expr_unary{A.unary_not{}, arg}', lambda a: f'F.on1({a}, F.v_not)', lambda xs: f"mono_not({', '.join(xs)})", L_)
fixed('property', '+name: String', ['base'], 'A.expr_property{base, name}', lambda a: f'F.on1({a}, v => F.v_key(v, name))', lambda xs: f"mono_key(name, {', '.join(xs)})", L_)
fixed('index', '', ['base', 'index'], 'A.expr_index{base, index}', lambda a, b: f'F.on2(FI.v_index, {a}, {b})', lambda xs: f"mono_index({', '.join(xs)})", L_)
fixed('binary', '+op: A.CypherBinaryOp', ['left', 'right'], 'A.expr_binary{op, left, right}', lambda a, b: f'F.binary_of(op, {a}, {b})', lambda xs: f"mono_binary(op, {', '.join(xs)})", L_)
SLICES = {}
for S in (0, 1):
    for T in (0, 1):
        nm = f"slice_{'sn'[1 - S]}{'sn'[1 - T]}"
        es = ['base'] + ['start'] * S + ['stop'] * T
        con = f"A.expr_slice{{base, {'Some{start}' if S else 'None{}'}, {'Some{stop}' if T else 'None{}'}, None{{}}}}"

        def K(b, *xs, S=S, T=T):
            xs = list(xs)
            s_ = f'F.int_of({xs.pop(0)})' if S else 'Some{None{}}'
            t_ = f'F.int_of({xs.pop(0)})' if T else 'Some{None{}}'
            return f'F.sl({b}, {s_}, {t_})'

        def rs_text(rs, S=S, T=T):
            rs = list(rs)
            out = [rs.pop(0), rs.pop(0) if S else 'R.eval_ok{None{}}', rs.pop(0) if T else 'R.eval_ok{None{}}', 'R.eval_ok{None{}}']
            return L_(out)
        SLICES[S, T] = (nm, es)
        fixed(nm, '', es, con, K, lambda xs, nm=nm: f"mono_{nm}({', '.join(xs)})", rs_text)

# --- constructs with a list of children ----------------------------------------------------------
# items_K(xs, m): the value of the construct over the items xs once their children are m
o.append(f'''# --- the items of a list literal, a call, a map literal and a CASE -----------------------

def list_items(xs: List<&2, {E}>, m: {MLME}, db: R.CypherDatabase, u: {ENV}) -> {MV}:
  match m:
    case None{{}}:
      None{{}}
    case Some{{us}}:
      F.sem(A.expr_list{{PX.items_replacing(xs, us)}}, db, u)

def map_items(xs: List<&2, A.CypherMapEntryExpr>, m: {MLME}, db: R.CypherDatabase, u: {ENV}) -> {MV}:
  match m:
    case None{{}}:
      None{{}}
    case Some{{us}}:
      F.sem(A.expr_map{{PX.entries_replacing(xs, us)}}, db, u)

# (r: what the ELSE becomes)
def case_items(xs: List<&2, A.CypherCaseBranch>, fallback: {ME}, r: {EM}, m: {MLME}, db: R.CypherDatabase, u: {ENV}) -> {MV}:
  match r:
    case R.eval_error{{error}}:
      None{{}}
    case R.eval_ok{{new}}:
      match m:
        case None{{}}:
          None{{}}
        case Some{{us}}:
          F.sem(A.expr_case{{None{{}}, PX.branches_replacing(xs, us), PX.replaced_maybe(new, fallback)}}, db, u)
''')


def step(name, extra, T, rule, monocall, item_pat, items):
    """one more item x (rewritten to r) before the rest (m)"""
    g = lambda r, m, spec: le(spec, f'{items}({item_pat} <> rest, both({r}, {m}), db, u)')
    body = match('r', [
        ('R.eval_error{error}', f"%Equal.sym({MV}, s1, None{{}}, none_of(s1, h1)) : {g('R.eval_error{error}', 'm', rule('_', 's2'))}\n{{==}}"),
        ('R.eval_ok{+c}', match('m', [
            ('None{}', f"%Equal.sym({MV}, s2, None{{}}, none_of(s2, h2)) : {g('R.eval_ok{c}', 'None{}', rule('s1', '_'))}\n{name}_none(s1)"),
            ('Some{+us}', monocall(sem('PX.replaced(c, x)'), f'{items}(rest, Some{{us}}, db, u)'))]))])
    define(f"{name}_none(s1: {MV}{extra}) -> {le(rule('s1', 'None{}'), 'None{}')}".replace('(s1: ' + MV + extra, '(' + (extra.lstrip(', ') + ', ' if extra else '') + 's1: ' + MV),
           match('s1', [('None{}', '{==}'), ('Some{v}', '{==}')]))
    ex = extra.lstrip(', ') + ', ' if extra else ''
    call_none = f"{name}_none({'key, ' if extra else ''}s1)"
    body = body.replace(f'{name}_none(s1)', call_none)
    define(f"{name}({DU}, {ex}+x: {E}, +rest: {T}, r: {EM}, m: {MLME}, +s1: {MV}, +s2: {MV}, h1: {le('s1', 'val(r, x, db, u)')}, h2: {le('s2', f'{items}(rest, m, db, u)')}) -> {g('r', 'm', rule('s1', 's2'))}", body)


step('list_step', '', f'List<&2, {E}>', lambda a, b: f'F.v_cons({a}, {b})', lambda t1, t2: f'mono_cons(s1, {t1}, s2, {t2}, h1, h2)', 'x', 'list_items')
step('map_step', ', +key: String', 'List<&2, A.CypherMapEntryExpr>', lambda a, b: f'F.v_put(key, {a}, {b})', lambda t1, t2: f'mono_put(key, s1, {t1}, s2, {t2}, h1, h2)', 'A.cypher_map_entry_expr{key, x}', 'map_items')

# a CASE's branch
VSPLIT = match('v', [(v, match('s2', [('None{}', '{==}'), ('Some{w}', '{==}')])) for v in VPATS])
define(f'case_rest_none(s1: {MV}, s2: {MV}) -> {{F.case_of(s1, s2, None{{}}) == None{{}} : {MV}}}', match('s1', [('None{}', '{==}'), ('Some{v}', VSPLIT)]))
define(f'case_then_none(s1: {MV}, s2: {MV}) -> {{F.case_of(s1, None{{}}, s2) == None{{}} : {MV}}}', match('s1', [('None{}', '{==}'), ('Some{v}', VSPLIT)]))


def cg(fb, rw_, rt, m, spec):
    return le(spec, f'case_items(A.cypher_case_branch{{None{{}}, when, then}} <> rest, fallback, {fb}, both(R.eval_ok{{None{{}}}}, both({rw_}, both({rt}, {m}))), db, u)')


def gone(si, hi, hole, spec_none, lemma):
    """si has no value (hi), so the CASE has none"""
    return f'%Equal.sym({MV}, {si}, None{{}}, none_of({si}, {hi})) : {hole}\n%Equal.sym({MV}, {spec_none}, None{{}}, {lemma}) : {{None{{}} == F.either(_, None{{}}) : {MV}}}\n{{==}}'


ER, OK = 'R.eval_error{error}', lambda c: f'R.eval_ok{{{c}}}'
body = match('rf', [
    (ER, gone('s3', 'h3', cg(ER, 'rw', 'rt', 'm', 'F.case_of(s1, s2, _)'), 'F.case_of(s1, s2, None{})', 'case_rest_none(s1, s2)')),
    ('R.eval_ok{+cf}', match('rw', [
        (ER, f"%Equal.sym({MV}, s1, None{{}}, none_of(s1, h1)) : {cg(OK('cf'), ER, 'rt', 'm', 'F.case_of(_, s2, s3)')}\n{{==}}"),
        ('R.eval_ok{+cw}', match('rt', [
            (ER, gone('s2', 'h2', cg(OK('cf'), OK('cw'), ER, 'm', 'F.case_of(s1, _, s3)'), 'F.case_of(s1, None{}, s3)', 'case_then_none(s1, s3)')),
            ('R.eval_ok{+ct}', match('m', [
                ('None{}', gone('s3', 'h3', cg(OK('cf'), OK('cw'), OK('ct'), 'None{}', 'F.case_of(s1, s2, _)'), 'F.case_of(s1, s2, None{})', 'case_rest_none(s1, s2)')),
                ('Some{+us}', f"mono_case(s1, {sem('PX.replaced(cw, when)')}, s2, {sem('PX.replaced(ct, then)')}, s3, case_items(rest, fallback, R.eval_ok{{cf}}, Some{{us}}, db, u), h1, h2, h3)")]))]))]))])
define(f"case_step({DU}, +when: {E}, +then: {E}, +rest: List<&2, A.CypherCaseBranch>, +fallback: {ME}, rf: {EM}, rw: {EM}, rt: {EM}, m: {MLME}, +s1: {MV}, +s2: {MV}, +s3: {MV}, "
       f"h1: {le('s1', 'val(rw, when, db, u)')}, h2: {le('s2', 'val(rt, then, db, u)')}, h3: {le('s3', 'case_items(rest, fallback, rf, m, db, u)')}) -> {cg('rf', 'rw', 'rt', 'm', 'F.case_of(s1, s2, s3)')}", body)
g = lambda r: le('s', f'case_items(Nil{{}}, Some{{x}}, {r}, Some{{Nil{{}}}}, db, u)')
define(f"case_else({DU}, +x: {E}, r: {EM}, +s: {MV}, h: {le('s', 'val(r, x, db, u)')}) -> {g('r')}",
       match('r', [(ER, 'h'), ('R.eval_ok{new}', match('new', [('None{}', 'h'), ('Some{y}', 'h')]))]))

# --- closing a construct's items into the construct --------------------------------------------
CL = f'{HOOK}, {CTX}'


def rest_of(name):
    return f'together({name}(~hook, xs, db, u, p))'


def close(name, extra, T, con, items, kid, walk_call, ks='{k}', items_x='', items_args='', pre=''):
    """val(rewrite(con)) is items(...)"""
    k = f'{kid}(~hook, xs, db, u, p)'
    tog = f'together({k})'
    full = ks.format(k=k)
    define(f"{name}_closed({CL}, {extra}+xs: {T}) -> {{val({RW(f'Some{{{con}}}')}, {con}, db, u) == {items}(xs, {items_args}{tog}, db, u) : {MV}}}", pre + f"""%Equal.sym({EM}, {RW(f'Some{{{con}}}')}, PX.subst_rebuilt(Some{{{con}}}, {full}, Nil{{}}), {walk_call}) : {{val(_, {con}, db, u) == {items}(xs, {items_args}{tog}, db, u) : {MV}}}
%Equal.sym({MV}, val(PX.subst_rebuilt(Some{{{con}}}, {full}, Nil{{}}), {con}, db, u), with_children({con}, Nil{{}}, together({full}), db, u), rebuilt_val({con}, {full}, Nil{{}}, db, u)) : {{_ == {items}(xs, {items_args}{tog}, db, u) : {MV}}}
{name}_whole({items_x}{'' if not items_x else ', '}xs, {tog}, db, u)""")


def transport(eq_lhs, eq_rhs, eq, s):
    """Le(s, eq_lhs) from Le(s, eq_rhs) (the term that follows)"""
    return f'%Equal.sym({MV}, {eq_lhs}, {eq_rhs}, {eq}) : {{_ == F.either({s}, _) : {MV}}}\n'


for nm, T, con, items in [('list', f'List<&2, {E}>', 'A.expr_list{xs}', 'list_items'), ('map', 'List<&2, A.CypherMapEntryExpr>', 'A.expr_map{xs}', 'map_items')]:
    define(f"{nm}_whole(+xs: {T}, m: {MLME}, {DU}) -> {{with_children({con}, Nil{{}}, m, db, u) == {items}(xs, m, db, u) : {MV}}}",
           match('m', [('None{}', '{==}'), ('Some{us}', '{==}')]))
close('list', '', f'List<&2, {E}>', 'A.expr_list{xs}', 'list_items', 'item_kids', 'list_walk(~hook, xs, Some{A.expr_list{xs}}, Nil{}, db, u, p)')
close('map', '', 'List<&2, A.CypherMapEntryExpr>', 'A.expr_map{xs}', 'map_items', 'entry_kids', 'map_walk(~hook, xs, Some{A.expr_map{xs}}, Nil{}, db, u, p)')

CASE = 'A.expr_case{None{}, xs, fallback}'
define(f"case_whole(+fallback: {ME}, r: {EM}, +xs: List<&2, A.CypherCaseBranch>, m: {MLME}, {DU}) -> {{with_children({CASE}, Nil{{}}, both(R.eval_ok{{None{{}}}}, both(r, m)), db, u) == case_items(xs, fallback, r, m, db, u) : {MV}}}",
       match('r', [(ER, '{==}'), ('R.eval_ok{new}', match('m', [('None{}', '{==}'), ('Some{us}', '{==}')]))]))
close('case', f'+fallback: {ME}, ', 'List<&2, A.CypherCaseBranch>', CASE, 'case_items', 'branch_kids',
      f'case_walk(~hook, None{{}}, fallback, xs, Some{{{CASE}}}, Nil{{}}, db, u, p)', ks=f"R.eval_ok{{None{{}}}} <> {RW('fallback')} <> {{k}}".replace('{', '{{').replace('}', '}}').replace('{{k}}', '{k}').replace('{{{k}}}', '{k}'),
      items_x=f"fallback, {RW('fallback')}", items_args=f"fallback, {RW('fallback')}, ")

# a call that is not shortestPath(pattern)
CALL = 'A.expr_function{name, xs, distinct}'
define(f"call_whole(+name: String, +distinct: Bool, +xs: List<&2, {E}>, m: {MLME}, +s: {MV}, h: {le('s', 'list_items(xs, m, db, u)')}, {DU}) -> {le('F.fn_of(name, distinct, db, s)', f'with_children({CALL}, Nil{{}}, m, db, u)')}".replace(f', {DU})', ')').replace('call_whole(', f'call_whole({DU}, '),
       match('m', [('None{}', f"%Equal.sym({MV}, s, None{{}}, none_of(s, h)) : {le('F.fn_of(name, distinct, db, _)', 'None{}')}\n{{==}}"),
                   ('Some{+us}', (lambda ys: f"%Equal.sym({MV}, F.sem(A.expr_function{{name, {ys}, distinct}}, db, u), F.fn_of(name, distinct, db, F.sem_go(A.expr_function{{name, {ys}, distinct}}, True{{}}, db, u, None{{}})), call_value(name, distinct, {ys}, db, u, None{{}})) : {{_ == F.either(F.fn_of(name, distinct, db, s), _) : {MV}}}\n"
                                  f"%Equal.sym({MV}, F.sem_go(A.expr_function{{name, {ys}, distinct}}, True{{}}, db, u, None{{}}), F.sem(A.expr_list{{{ys}}}, db, u), args_list(name, distinct, {ys}, db, u)) : {{F.fn_of(name, distinct, db, _) == F.either(F.fn_of(name, distinct, db, s), F.fn_of(name, distinct, db, _)) : {MV}}}\n"
                                  f"mono_call(name, distinct, db, s, F.sem(A.expr_list{{{ys}}}, db, u), h)")('PX.items_replacing(xs, us)'))]))
WALK = f'PX.subst_go(~hook, Some{{{CALL}}}, 0n, Nil{{}}, Some{{{CALL}}}, PX.subst_walk{{Nil{{}}}}, PX.subst_context{{db, u, p}})'
KI = 'item_kids(~hook, xs, db, u, p)'
define(f"call_args({CL}, +name: String, +distinct: Bool, +xs: List<&2, {E}>, +s: {MV}, h: {le('s', f'list_items(xs, together({KI}), db, u)')}) -> {le('F.fn_of(name, distinct, db, s)', f'val({WALK}, {CALL}, db, u)')}",
       f"%Equal.sym({EM}, {WALK}, PX.subst_rebuilt(Some{{{CALL}}}, {KI}, Nil{{}}), call_walk(~hook, name, distinct, xs, Some{{{CALL}}}, Nil{{}}, db, u, p)) : {{val(_, {CALL}, db, u) == F.either(F.fn_of(name, distinct, db, s), val(_, {CALL}, db, u)) : {MV}}}\n"
       + transport(f'val(PX.subst_rebuilt(Some{{{CALL}}}, {KI}, Nil{{}}), {CALL}, db, u)', f'with_children({CALL}, Nil{{}}, together({KI}), db, u)', f'rebuilt_val({CALL}, {KI}, Nil{{}}, db, u)', 'F.fn_of(name, distinct, db, s)')
       + f'call_whole(db, u, name, distinct, xs, together({KI}), s, h)')


def epat(n, fs):
    return f"A.{n}{{{', '.join('+' + x for x in fs)}}}"


o.append("# a pattern as an argument has no value, so the arguments have none\n")
define(f'NoneIfPattern(x: {E}, +s: {MV}) -> Type', match('x', [(epat(n, fs).replace('+', ''), f'{{s == None{{}} : {MV}}}' if n == 'expr_pattern' else '{0n == 0n : Nat}') for n, fs in EXPRS]))
define(f"pattern_argument(x: {E}, +s: {MV}, {CTX}) -> NoneIfPattern(x, F.v_cons({V('x')}, s))".replace(', +s:', ', -s:'), match('x', [(epat(n, fs), '{==}') for n, fs in EXPRS]))
XS = lambda x: CALL.replace('xs', x)


def call_case(n, fs):
    x = f"A.{n}{{{', '.join(fs)}}}"
    args = lambda r: f'call_args(~hook, db, u, p, name, distinct, {x} <> {r}, s, h)'
    if n == 'expr_pattern':
        one = f"%Equal.sym({MV}, s, None{{}}, hx) : {{{{0n == 0n : Nat}} == {{0n == 0n : Nat}} : Type}}\n{{==}}"
        goal = f"val({RW(f'Some{{{XS(x + " <> Nil{}")}}}')}, {XS(x + ' <> Nil{}')}, db, u)"
        one = f"%Equal.sym({MV}, s, None{{}}, hx) : {le('F.fn_of(name, distinct, db, _)', goal)}\n{{==}}"
    else:
        one = args('Nil{}')
    return match('rest', [('Nil{}', one), ('+y <> +more', args('y <> more'))])


define(f"call_items({CL}, +name: String, +distinct: Bool, +x: {E}, +rest: List<&2, {E}>, +s: {MV}, hx: NoneIfPattern(x, s), h: {le('s', 'list_items(x <> rest, together(item_kids(~hook, x <> rest, db, u, p)), db, u)')}) -> {le('F.fn_of(name, distinct, db, s)', f'val({RW(f"Some{{{XS("x <> rest")}}}")}, {XS("x <> rest")}, db, u)')}",
       match('x', [(epat(n, fs), call_case(n, fs)) for n, fs in [(n, ['x_' + f for f in fs]) for n, fs in EXPRS]]))

# --- the truth of an operand or a condition -------------------------------------------------------
RV = lambda e: f"val({RW(f'Some{{{e}}}')}, {e}, db, u)"
TR = lambda e, v=None: f"F.truth_of(Some{{p}}, {e}, {v or V(e)}, db, u)"
OPD = lambda l, e: f"F.operand_of(Some{{p}}, {l}, {e}, {V(e)}, db, u)"


def split_truth(name, head, right, pattern_proof, hook_=''):
    """Le(T(e), right(e)) from Le(V(e), right(e)), and the same for what an operator reads"""
    define(f"{name}_truth({head}+e: {E}, {CTX}, h: {le(V('e'), right('e'))}) -> {le(TR('e'), right('e'))}",
           match('e', [(epat(n, fs), pattern_proof if n == 'expr_pattern' else 'h') for n, fs in EXPRS]))
    define(f"{name}_operand({head}logic: Bool, +e: {E}, {CTX}, h: {le(V('e'), right('e'))}) -> {le(OPD('logic', 'e'), right('e'))}",
           match('logic', [('True{}', f'{name}_truth({hook_}e, db, u, p, h)'), ('False{}', 'h')]))


o.append('# --- V(e) is kept by the rewriting ------------------------------------------------------\n')
split_truth('rewritten', HOOK + ', ', RV, 'pattern_val(PE.match_pattern(pattern, db, u, p), A.expr_pattern{pattern}, db, u)', '~hook, ')

ITEMS = lambda kid, items, xs, more='': f'{items}({xs}, {more}together({kid}(~hook, {xs}, db, u, p)), db, u)'
TRIV = '{0n == 0n : Nat}'
claim_cases = []
for n, fs in EXPRS:
    if n == 'expr_function':
        b = le(V('A.expr_function{name, xs, distinct}', args='True{}'), ITEMS('item_kids', 'list_items', 'xs'))
    elif n == 'expr_list':
        b = le(V('A.expr_list{xs}'), ITEMS('item_kids', 'list_items', 'xs'))
    elif n == 'expr_map':
        b = le(V('A.expr_map{xs}'), ITEMS('entry_kids', 'map_items', 'xs'))
    elif n == 'expr_case':
        b = match('input', [('None{}', le(V('A.expr_case{None{}, branches, fallback}'), ITEMS('branch_kids', 'case_items', 'branches', f"fallback, {RW('fallback')}, "))), ('Some{x}', TRIV)])
    else:
        b = TRIV
    claim_cases.append((epat(n, fs), b))
o.append("# what is proved of e: its own claim, or, for a list literal, a call, a map\n# literal or a CASE holding the items left, that of those items\n")
define(f'Rewritten({HOOK}, items: Bool, +e: {E}, {CTX}) -> Type', match('items', [('False{}', le(V('e'), RV('e'))), ('True{}', match('e', claim_cases))]))


def IH(e, items='False{}'):
    return f'rewritten(~hook, {e}, {items}, db, u, p)'


def modes(false_, true_='{==}'):
    return match('items', [('False{}', false_), ('True{}', true_)])


R_ = lambda e: RW(f'Some{{{e}}}')
body = {}
body['expr_variable'] = modes('same(F.record_get(name, u))')
body['expr_property'] = modes(f"property_val(db, u, name, base, {R_('base')}, {V('base')}, {IH('base')})")
body['expr_index'] = modes(f"index_val(db, u, base, {R_('base')}, {V('base')}, index, {R_('index')}, {V('index')}, {IH('base')}, {IH('index')})")
body['expr_unary'] = match('op', [('A.unary_not{}', modes(f"not_val(db, u, arg, {R_('arg')}, {TR('arg')}, rewritten_truth(~hook, arg, db, u, p, {IH('arg')}))"))] + [(f'A.unary_{x}{{}}', modes('{==}')) for x in ('plus', 'minus')])
LG = 'F.is_logic(op)'
body['expr_binary'] = modes(f"binary_val(db, u, op, left, {R_('left')}, {OPD(LG, 'left')}, right, {R_('right')}, {OPD(LG, 'right')}, rewritten_operand(~hook, {LG}, left, db, u, p, {IH('left')}), rewritten_operand(~hook, {LG}, right, db, u, p, {IH('right')}))")


def slice_body(leaf, md):
    def stop(S):
        def step(T):
            return match('step', [('None{}', md(leaf(S, T))), ('Some{x}', md('{==}'))])
        return match('stop', [('None{}', step(0)), ('Some{+t}', step(1))])
    return match('start', [('None{}', stop(0)), ('Some{+s}', stop(1))])


def slice_args(S, T):
    return ['base'] + ['s'] * S + ['t'] * T


body['expr_slice'] = slice_body(lambda S, T: f"{SLICES[S, T][0]}_val(db, u, {', '.join(f'{e}, {R_(e)}, {V(e)}' for e in slice_args(S, T))}, {', '.join(IH(e) for e in slice_args(S, T))})", modes)
body['expr_exists'] = modes('pattern_val(PE.match_pattern(pattern, db, u, p), A.expr_exists{pattern}, db, u)')


def closed(nm, con, items_term, spec, inner, extra=''):
    return transport(f"val({RW(f'Some{{{con}}}')}, {con}, db, u)", items_term, f'{nm}_closed(~hook, db, u, p, {extra})'.replace(', )', ')'), spec) + inner


def list_body(nm, con, kid, items, pat, item, step_call):
    xs = item + ' <> rest'
    nil = '{==}'
    return match('xs', [('Nil{}', modes(nil)), (pat + ' <> +rest', modes(
        closed(nm, con(xs), ITEMS(kid, items, xs), V(con(xs)), step_call, xs), step_call))])


XI = lambda kid, rest: f'together({kid}(~hook, {rest}, db, u, p))'
lstep = f"list_step(db, u, x, rest, {R_('x')}, {XI('item_kids', 'rest')}, {V('x')}, {V('A.expr_list{rest}')}, {IH('x')}, {IH('A.expr_list{rest}', 'True{}')})"
body['expr_list'] = list_body('list', lambda xs: f'A.expr_list{{{xs}}}', 'item_kids', 'list_items', '+x', 'x', lstep)
mstep = f"map_step(db, u, key, x, rest, {R_('x')}, {XI('entry_kids', 'rest')}, {V('x')}, {V('A.expr_map{rest}')}, {IH('x')}, {IH('A.expr_map{rest}', 'True{}')})"
body['expr_map'] = list_body('map', lambda xs: f'A.expr_map{{{xs}}}', 'entry_kids', 'map_items', 'A.cypher_map_entry_expr{+key, +x}', 'A.cypher_map_entry_expr{key, x}', mstep)
RF = 'A.expr_function{name, rest, distinct}'
fstep = f"list_step(db, u, x, rest, {R_('x')}, {XI('item_kids', 'rest')}, {V('x')}, {V(RF, args='True{}')}, {IH('x')}, {IH(RF, 'True{}')})"
FS_ = f"F.v_cons({V('x')}, {V(RF, args='True{}')})"
body['expr_function'] = match('xs', [('Nil{}', modes('call_args(~hook, db, u, p, name, distinct, Nil{}, Some{A.cypher_list{Nil{}}}, {==})')),
                                     ('+x <> +rest', modes(f"call_items(~hook, db, u, p, name, distinct, x, rest, {FS_}, pattern_argument(x, {V(RF, args='True{}')}, db, u, p), {fstep})", fstep))])
CR = 'A.expr_case{None{}, rest, fallback}'
BR = 'A.cypher_case_branch{None{}, when, then} <> rest'
CB = lambda xs, fb='fallback': f'A.expr_case{{None{{}}, {xs}, {fb}}}'
cstep = (f"case_step(db, u, when, then, rest, fallback, {RW('fallback')}, {R_('when')}, {R_('then')}, {XI('branch_kids', 'rest')}, {TR('when')}, {V('then')}, {V(CR)}, "
         f"rewritten_truth(~hook, when, db, u, p, {IH('when')}), {IH('then')}, {IH(CR, 'True{}')})")
CI = lambda xs, fb='fallback': ITEMS('branch_kids', 'case_items', xs, f"{fb}, {RW(fb)}, ")
else_ = f"case_else(db, u, f, {R_('f')}, {V('f')}, {IH('f')})"
SOMEF = 'Some{f}'
body['expr_case'] = match('input', [('Some{x}', modes('{==}')), ('None{}', match('branches', [
    ('Nil{}', match('fallback', [('None{}', modes('{==}')), ('Some{+f}', modes(closed('case', CB('Nil{}', SOMEF), CI('Nil{}', SOMEF), V('f'), else_, 'Some{f}, Nil{}'), else_))])),
    ('A.cypher_case_branch{copy, +when, +then} <> +rest', match('copy', [('Some{x}', modes('{==}')), ('None{}', modes(closed('case', CB(BR), CI(BR), V(CB(BR)), cstep, f'fallback, {BR}'), cstep))]))]))])
define(f'rewritten({HOOK}, e: {E}, items: Bool, {CTX}) -> Rewritten(~hook, items, e, db, u, p)', match('e', [(epat(n, fs), body.get(n, modes('{==}'))) for n, fs in EXPRS]))


# --- V(e) without patterns, and V(e) against F.sem(e) -------------------------------------------
o.append(f'''# --- an expression without patterns, and the values of the semantics without patterns ---

def left_false(a: Bool, b: Bool, h: {{Bool.or(a, b) == False{{}} : Bool}}) -> {{a == False{{}} : Bool}}:
  match a:
    case True{{}}:
      h
    case False{{}}:
      {{==}}

def right_false(a: Bool, -b: Bool, h: {{Bool.or(a, b) == False{{}} : Bool}}) -> {{b == False{{}} : Bool}}:
  match a:
    case True{{}}:
      Equal.cong(Bool, Bool, c => Bool.pick(Bool, c, b, False{{}}), True{{}}, False{{}}, h)
    case False{{}}:
      h

def not_bare(-x: {MV}, -y: {MV}, h: {{True{{}} == False{{}} : Bool}}) -> {{x == y : {MV}}}:
  Equal.cong(Bool, {MV}, c => Bool.pick({MV}, c, x, y), True{{}}, False{{}}, h)
''')
HAS = lambda m: f'PX.maybe_has_pattern({m})'
HE = lambda e: HAS(f'Some{{{e}}}')


def induct(name, left, right, has, truths, exists):
    """Le(left(e), right(e)) for the semantics read with other patterns. left/right: pats of each side;
    has: the hypothesis that e holds no pattern (None: no hypothesis)"""
    hp = f', +h: {{{HE("e")} == False{{}} : Bool}}' if has else ''
    Lf, Rt = (lambda e, a='False{}': V(e, left, a)), (lambda e, a='False{}': V(e, right, a))
    c = ', h' if has else ''

    def orh(parts, i, h='h'):
        """the hypothesis on the i-th of parts, from h on their Bool.or (right nested)"""
        if not has:
            return None
        if i == 0:
            return h if len(parts) == 1 else f"left_false({parts[0]}, {ors(parts[1:])}, {h})"
        return orh(parts[1:], i - 1, f"right_false({parts[0]}, {ors(parts[1:])}, {h})")

    def ors(parts):
        return parts[0] if len(parts) == 1 else f'Bool.or({parts[0]}, {ors(parts[1:])})'

    def rec(e, h, items='False{}'):
        return f"{name}({e}, {items}, db, u, p{', ' + h if has else ''})"
    if truths == 'left':
        TL, TRt = (lambda e: TR(e, Lf(e))), Rt
        OL, ORt = (lambda l, e: OPD(l, e)), (lambda l, e: Rt(e))
    else:
        TL, TRt = Lf, (lambda e: TR(e, Rt(e)))
        OL, ORt = (lambda l, e: Lf(e)), (lambda l, e: OPD(l, e))
    define(f"{name}_truth(+e: {E}, {CTX}, h0: {le(Lf('e'), Rt('e'))}{hp}) -> {le(TL('e'), TRt('e'))}".replace(', +h:', ', h:'),
           match('e', [(epat(n, fs), ('{==}' if not has else f"not_bare({Rt('A.expr_pattern{pattern}')}, F.either({TL('A.expr_pattern{pattern}')}, {Rt('A.expr_pattern{pattern}')}), h)") if n == 'expr_pattern' else 'h0') for n, fs in EXPRS]))
    define(f"{name}_operand(logic: Bool, +e: {E}, {CTX}, h0: {le(Lf('e'), Rt('e'))}{hp}) -> {le(OL('logic', 'e'), ORt('logic', 'e'))}".replace(', +h:', ', h:'),
           match('logic', [('True{}', f'{name}_truth(e, db, u, p, h0{c})'), ('False{}', 'h0')]))
    FN = 'A.expr_function{name, xs, distinct}'
    define(f'{name.capitalize()}(items: Bool, +e: {E}, {CTX}) -> Type', match('items', [('False{}', le(Lf('e'), Rt('e'))), ('True{}', match('e', [
        (epat(n, fs), le(Lf(FN, 'True{}'), Rt(FN, 'True{}')) if n == 'expr_function' else TRIV) for n, fs in EXPRS]))]))

    def two(fn, es, parts):
        return f"{fn}({', '.join(f'{Lf(e)}, {Rt(e)}' for e in es)}, {', '.join(rec(e, orh(parts, i)) for i, e in enumerate(es))})"
    b = {}
    b['expr_literal'] = modes('{==}')
    b['expr_variable'] = modes('same(F.record_get(name, u))')
    b['expr_property'] = modes(f"mono_key(name, {Lf('base')}, {Rt('base')}, {rec('base', 'h')})")
    b['expr_index'] = modes(two('mono_index', ['base', 'index'], [HE('base'), HE('index')]))
    b['expr_unary'] = match('op', [('A.unary_not{}', modes(f"mono_not({TL('arg')}, {TRt('arg')}, {name}_truth(arg, db, u, p, {rec('arg', 'h')}{c}))"))] + [(f'A.unary_{x}{{}}', modes('{==}')) for x in ('plus', 'minus')])
    hl, hr = orh([HE('left'), HE('right')], 0), orh([HE('left'), HE('right')], 1)
    opd = lambda e, h: f"{name}_operand({LG}, {e}, db, u, p, {rec(e, h)}{', ' + h if has else ''})"
    b['expr_binary'] = modes(f"mono_binary(op, {OL(LG, 'left')}, {ORt(LG, 'left')}, {OL(LG, 'right')}, {ORt(LG, 'right')}, {opd('left', hl)}, {opd('right', hr)})")

    def sl_leaf(S, T):
        es = slice_args(S, T)
        parts = [HE('base'), HE('s') if S else 'False{}', HE('t') if T else 'False{}', 'False{}']
        idx = [0] + [1] * S + [2] * T
        return f"mono_{SLICES[S, T][0]}({', '.join(f'{Lf(e)}, {Rt(e)}' for e in es)}, {', '.join(rec(e, orh(parts, i)) for e, i in zip(es, idx))})"
    b['expr_slice'] = slice_body(sl_leaf, modes)
    b['expr_exists'] = modes(exists)

    def items(con, pat, item, K, parts):
        r = con('rest')
        return match('xs', [('Nil{}', modes('{==}')), (pat + ' <> +rest', modes(
            f"{K}{Lf('x')}, {Rt('x')}, {Lf(r)}, {Rt(r)}, {rec('x', orh(parts(r), 0))}, {rec(r, orh(parts(r), 1))})"))])
    b['expr_list'] = items(lambda xs: f'A.expr_list{{{xs}}}', '+x', 'x', 'mono_cons(', lambda r: [HE('x'), HE(r)])
    b['expr_map'] = items(lambda xs: f'A.expr_map{{{xs}}}', 'A.cypher_map_entry_expr{+key, +x}', 'x', 'mono_put(key, ', lambda r: [HE('x'), HE(r)])
    TT = 'True{}'
    fp = [HE('x'), HE(RF)]
    args = f"mono_cons({Lf('x')}, {Rt('x')}, {Lf(RF, TT)}, {Rt(RF, TT)}, {rec('x', orh(fp, 0))}, {rec(RF, orh(fp, 1), TT)})"
    b['expr_function'] = match('xs', [('Nil{}', modes(f"same(F.fn_of(name, distinct, db, Some{{A.cypher_list{{Nil{{}}}}}}))")), ('+x <> +rest', modes(
        f"mono_call(name, distinct, db, F.v_cons({Lf('x')}, {Lf(RF, TT)}), F.v_cons({Rt('x')}, {Rt(RF, TT)}), {args})", args))])
    cp = [HE('when'), HE('then'), HE(CR)]
    b['expr_case'] = match('input', [('Some{x}', modes('{==}')), ('None{}', match('branches', [
        ('Nil{}', match('fallback', [('None{}', modes('{==}')), ('Some{+f}', modes(rec('f', 'h')))])),
        ('A.cypher_case_branch{copy, +when, +then} <> +rest', match('copy', [('Some{x}', modes('{==}')), ('None{}', modes(
            f"mono_case({TL('when')}, {TRt('when')}, {Lf('then')}, {Rt('then')}, {Lf(CR)}, {Rt(CR)}, {name}_truth(when, db, u, p, {rec('when', orh(cp, 0))}{', ' + orh(cp, 0) if has else ''}), {rec('then', orh(cp, 1))}, {rec(CR, orh(cp, 2))})"))]))]))])
    define(f'{name}(e: {E}, items: Bool, {CTX}{hp}) -> {name.capitalize()}(items, e, db, u, p)', match('e', [(epat(n, fs), b.get(n, modes('{==}'))) for n, fs in EXPRS]))


HM = 'F.has_match_in(PE.match_pattern(pattern, db, u, p))'
induct('bare', 'Some{p}', 'None{}', True, 'left', f"not_bare(None{{}}, F.either({HM}, None{{}}), h)")
induct('extends', 'None{}', 'Some{p}', False, 'right', '{==}')

# --- the laws ---------------------------------------------------------------------------------------
dfn = lambda spec, got: f'{{{got} == L.defined_as({spec}, {got}) : {EV}}}'
o.append(f'''# --- the laws --------------------------------------------------------------------------------

# an answer that has the values of t has those of s, if t has them
def carried(s: {MV}, -t: {MV}, -got: {EV}, h: {le('s', 't')}, g: {dfn('t', 'got')}) -> {dfn('s', 'got')}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{v}}:
      %h : {{got == L.defined_as(_, got) : {EV}}}
      g

# the rewritten expression evaluated
def evaluated({CTX}, r: {EM}, +e: {E}, +s: {MV}, h: {le('s', 'val(r, e, db, u)')}) -> {dfn('s', 'PX.subst_value(r, Some{e}, PX.subst_context{db, u, p})')}:
  match r:
    case R.eval_error{{+error}}:
      %Equal.sym({MV}, s, None{{}}, none_of(s, h)) : {dfn('_', 'R.eval_error{error}')}
      {{==}}
    case R.eval_ok{{new}}:
      match new:
        case None{{}}:
          carried(s, {sem('e')}, E.eval(e, db, u, p), h, L.sound(e, db, u, p))
        case Some{{+x}}:
          carried(s, {sem('x')}, E.eval(x, db, u, p), h, L.sound(x, db, u, p))

# the evaluator, which rewrites an expression only if it holds a pattern
def entered({HOOK}, c: Bool, +e: {E}, +s: {MV}, {CTX}, hr: {le('s', RV('e'))}, hb: {{c == False{{}} : Bool}} -> {le('s', sem('e'))}) -> {dfn('s', f"PX.subst_value(PX.subst_when(c, _ => {RW('Some{e}')}), Some{{e}}, PX.subst_context{{db, u, p}})")}:
  match c:
    case True{{}}:
      evaluated(db, u, p, {RW('Some{e}')}, e, s, hr)
    case False{{}}:
      carried(s, {sem('e')}, E.eval(e, db, u, p), hb({{==}}), L.sound(e, db, u, p))

# a truth value is still the answer
def tested(s: {MV}, -got: {EV}, h: {dfn('s', 'got')}) -> {dfn('F.on1(s, F.v_truth)', 'got')}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{v}}:
''' + ind(match('v', [(v.replace('+', ''), 'h' if 'null' in v or 'bool' in v else '{==}') for v in VPATS]), 6) + f'''
def value_proof({HOOK}, +e: {E}, {CTX}) -> {dfn('F.value(e, db, u, p)', 'PX.eval_expression_with(~hook, e, db, u, p)')}:
  entered(~hook, PX.has_pattern(e), e, F.value(e, db, u, p), db, u, p, rewritten(~hook, e, False{{}}, db, u, p), h => bare(e, False{{}}, db, u, p, h))

def truth_proof({HOOK}, +e: {E}, {CTX}) -> {dfn('F.truth(e, db, u, p)', 'PX.eval_expression_with(~hook, e, db, u, p)')}:
  tested({TR('e')}, PX.eval_expression_with(~hook, e, db, u, p), entered(~hook, PX.has_pattern(e), e, {TR('e')}, db, u, p, rewritten_truth(~hook, e, db, u, p, rewritten(~hook, e, False{{}}, db, u, p)), +h => bare_truth(e, db, u, p, bare(e, False{{}}, db, u, p, h), h)))

def PL.value_sound(hook, e, db, u, params):
  value_proof(~hook, e, db, u, params)

def PL.truth_sound(hook, e, db, u, params):
  truth_proof(~hook, e, db, u, params)

def PL.value_extends(e, db, u, params):
  extends(e, False{{}}, db, u, params)
''')
open(sys.argv[1], 'w').write('\n'.join(o))
