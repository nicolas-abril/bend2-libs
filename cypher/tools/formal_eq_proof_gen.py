"""Writes FormalEqProof.bend: the proof that the evaluator's =, <> and IN
return every value FormalEq.bend's semantics defines.

    python3 cypher/tools/formal_eq_proof_gen.py cypher/FormalEqProof.bend

The main lemma (eq_ok) splits both values into their constructors, so its
cases are generated; so are the small lemmas that case on three truth values.
Check with `bend cypher/FormalEqProof.bend --check-only`.
"""
import sys
EV='R.CypherEval<A.CypherValue>'; V='A.CypherValue'
MB='Maybe<&2, Bool>'; MT='Maybe<&2, S.Truth>'
TRUTHS=[('S.yes{}','Some{True{}}','A.cypher_bool{True{}}'),('S.no{}','Some{False{}}','A.cypher_bool{False{}}'),('S.unknown{}','None{}','A.cypher_null{}')]
o=[]
o.append(f'''# The proof that the evaluator's =, <> and IN return every value the semantics
# of FormalEq.bend defines: eq_value, neq_value and in_value, for all values.
# The evaluator's equality (E.ternary_eq_in) is a structural recursion on the
# left value, as the semantics' (S.eq3) is; eq_ok is the induction, and what
# the two write differently (the evaluator's helpers on a map's keys, its
# accumulator in IN) is bridged by the lemmas before it.
#
# This file is written by tools/formal_eq_proof_gen.py.
import Base
import ./Word64.bend as W
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./FormalLaws.bend as L
import ./FormalEq.bend as S

# --- what the evaluator must answer -----------------------------------------------
# as L.defined_as: the semantics' answer where it has one, anything (got)
# where it has none; in the evaluator's three types of answer

def tb(t: S.Truth) -> {MB}:
  match t:
    case S.yes{{}}:
      Some{{True{{}}}}
    case S.no{{}}:
      Some{{False{{}}}}
    case S.unknown{{}}:
      None{{}}

def dt(s: {MT}, got: {MB}) -> {MB}:
  match s:
    case None{{}}:
      got
    case Some{{t}}:
      tb(t)

def db(s: {MB}, got: Bool) -> Bool:
  match s:
    case None{{}}:
      got
    case Some{{c}}:
      c

def dv(s: {MT}, got: {V}) -> {V}:
  match s:
    case None{{}}:
      got
    case Some{{t}}:
      S.truth_value(t)

# the truth an accumulated "one comparison was null" stands for, in IN
def sawt(saw: Bool) -> S.Truth:
  match saw:
    case True{{}}:
      S.unknown{{}}
    case False{{}}:
      S.no{{}}

# --- small steps -------------------------------------------------------------------

def truth_ok(c: Bool) -> {{Some{{c}} == dt(Some{{S.truth(c)}}, Some{{c}}) : {MB}}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}
''')
# and_ok
s=f'''
# the evaluator's three-valued AND against the lists' and maps' rule
def and_ok(
  s1: {MT}, s2: {MT}, +g1: {MB}, +g2: {MB},
  +h1: {{g1 == dt(s1, g1) : {MB}}},
  +h2: {{g2 == dt(s2, g2) : {MB}}}
) -> {{E.ternary_and(g1, g2) == dt(S.both(s1, s2), E.ternary_and(g1, g2)) : {MB}}}:
  match s1:
    case None{{}}:
      {{==}}
    case Some{{t1}}:
      match t1:
'''
for t1,b1,_ in TRUTHS:
    s+=f"        case {t1}:\n          match s2:\n            case None{{}}:\n              {{==}}\n            case Some{{t2}}:\n              match t2:\n"
    for t2,b2,_ in TRUTHS:
        s+=f"                case {t2}:\n"
        s+=f"                  %Equal.sym({MB}, g1, {b1}, h1) : {{E.ternary_and(_, g2) == dt(S.both(Some{{{t1}}}, Some{{{t2}}}), E.ternary_and(_, g2)) : {MB}}}\n"
        s+=f"                  %Equal.sym({MB}, g2, {b2}, h2) : {{E.ternary_and({b1}, _) == dt(S.both(Some{{{t1}}}, Some{{{t2}}}), E.ternary_and({b1}, _)) : {MB}}}\n"
        s+="                  {==}\n"
o.append(s)
o.append(f'''
# a comparison made only where a condition holds (the lists' lengths, the
# maps' keys), the answer being false where it does not
def pick_ok(
  ce: Bool, +cs: Bool, +g: {MB}, +s: {MT},
  hc: {{ce == cs : Bool}},
  h: {{g == dt(s, g) : {MB}}}
) -> {{Bool.pick({MB}, ce, g, Some{{False{{}}}}) == dt(Bool.pick({MT}, cs, s, Some{{S.no{{}}}}), Bool.pick({MB}, ce, g, Some{{False{{}}}})) : {MB}}}:
  match ce:
    case True{{}}:
      %hc : {{g == dt(Bool.pick({MT}, _, s, Some{{S.no{{}}}}), g) : {MB}}}
      h
    case False{{}}:
      %hc : {{Some{{False{{}}}} == dt(Bool.pick({MT}, _, s, Some{{S.no{{}}}}), Some{{False{{}}}}) : {MB}}}
      {{==}}

# the same under the semantics' own condition d (the maps have distinct
# keys), which the evaluator does not look at
def map_ok(
  d: Bool, +ce: Bool, +cs: Bool, +g: {MB}, +s: {MT},
  hc: {{ce == cs : Bool}},
  h: {{g == dt(s, g) : {MB}}}
) -> {{Bool.pick({MB}, ce, g, Some{{False{{}}}}) == dt(Bool.pick({MT}, d, Bool.pick({MT}, cs, s, Some{{S.no{{}}}}), None{{}}), Bool.pick({MB}, ce, g, Some{{False{{}}}})) : {MB}}}:
  match d:
    case True{{}}:
      pick_ok(ce, cs, g, s, hc, h)
    case False{{}}:
      {{==}}

def nil_ok(d: Bool) -> {{Some{{False{{}}}} == dt(Bool.pick({MT}, d, Some{{S.no{{}}}}, None{{}}), Some{{False{{}}}}) : {MB}}}:
  match d:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

# --- the evaluator's helpers on lists and maps are the semantics' -------------------

def length_ok(xs: List<&2, {V}>, ys: List<&2, {V}>) -> {{E.eq_same_length(xs, ys) == S.same_length(xs, ys) : Bool}}:
  match xs:
    case Nil{{}}:
      match ys:
        case Nil{{}}:
          {{==}}
        case y <> yr:
          {{==}}
    case x <> xr:
      match ys:
        case Nil{{}}:
          {{==}}
        case y <> yr:
          length_ok(xr, yr)

def count_ok(xs: List<&2, A.CypherMapEntry>, ys: List<&2, A.CypherMapEntry>) -> {{E.eq_same_count(xs, ys) == S.same_count(xs, ys) : Bool}}:
  match xs:
    case Nil{{}}:
      match ys:
        case Nil{{}}:
          {{==}}
        case y <> yr:
          {{==}}
    case x <> xr:
      match ys:
        case Nil{{}}:
          {{==}}
        case y <> yr:
          count_ok(xr, yr)

def has_pick(c: Bool, +x: Bool, +y: Bool, ih: {{x == y : Bool}}) -> {{Bool.pick(Bool, c, True{{}}, x) == Bool.pick(Bool, c, True{{}}, y) : Bool}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      ih

def has_ok(+k: String, ys: List<&2, A.CypherMapEntry>) -> {{E.eq_has_key(k, ys) == S.has_key(k, ys) : Bool}}:
  match ys:
    case Nil{{}}:
      {{==}}
    case A.cypher_map_entry{{key, value}} <> +rest:
      has_pick(String.eq(k, key), E.eq_has_key(k, rest), S.has_key(k, rest), has_ok(k, rest))

def get_pick(c: Bool, +value: {V}, +x: {V}, +y: {V}, ih: {{x == y : {V}}}) -> {{Bool.pick({V}, c, value, x) == Bool.pick({V}, c, value, y) : {V}}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      ih

def get_ok(+k: String, ys: List<&2, A.CypherMapEntry>) -> {{E.eq_key_value(k, ys) == S.pairs_get(k, ys) : {V}}}:
  match ys:
    case Nil{{}}:
      {{==}}
    case A.cypher_map_entry{{key, value}} <> +rest:
      get_pick(String.eq(k, key), value, E.eq_key_value(k, rest), S.pairs_get(k, rest), get_ok(k, rest))

def keys_in_ok(xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> {{E.eq_keys_in(xs, ys) == S.keys_in(xs, ys) : Bool}}:
  match xs:
    case Nil{{}}:
      {{==}}
    case A.cypher_map_entry{{+key, value}} <> +rest:
      %has_ok(key, ys) : {{Bool.and(E.eq_has_key(key, ys), E.eq_keys_in(rest, ys)) == Bool.and(_, S.keys_in(rest, ys)) : Bool}}
      %keys_in_ok(rest, ys) : {{Bool.and(E.eq_has_key(key, ys), E.eq_keys_in(rest, ys)) == Bool.and(E.eq_has_key(key, ys), _) : Bool}}
      {{==}}

def same_keys_ok(+xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> {{E.eq_same_keys(xs, ys) == S.same_keys(xs, ys) : Bool}}:
  %count_ok(xs, ys) : {{E.eq_same_keys(xs, ys) == Bool.and(_, Bool.and(S.keys_in(xs, ys), S.keys_in(ys, xs))) : Bool}}
  %keys_in_ok(xs, ys) : {{E.eq_same_keys(xs, ys) == Bool.and(E.eq_same_count(xs, ys), Bool.and(_, S.keys_in(ys, xs))) : Bool}}
  %keys_in_ok(ys, xs) : {{E.eq_same_keys(xs, ys) == Bool.and(E.eq_same_count(xs, ys), Bool.and(E.eq_keys_in(xs, ys), _)) : Bool}}
  {{==}}

# --- paths --------------------------------------------------------------------------
# the evaluator compares two paths with R.value_eq, element by element

def band_ok(
  s1: {MB}, s2: {MB}, +g1: Bool, +g2: Bool,
  h1: {{g1 == db(s1, g1) : Bool}},
  h2: {{g2 == db(s2, g2) : Bool}}
) -> {{Bool.and(g1, g2) == db(S.same_and(s1, s2), Bool.and(g1, g2)) : Bool}}:
  match s1:
    case None{{}}:
      {{==}}
    case Some{{+c1}}:
      match s2:
        case None{{}}:
          {{==}}
        case Some{{+c2}}:
          %Equal.sym(Bool, g1, c1, h1) : {{Bool.and(_, g2) == db(S.same_and(Some{{c1}}, Some{{c2}}), Bool.and(_, g2)) : Bool}}
          %Equal.sym(Bool, g2, c2, h2) : {{Bool.and(c1, _) == db(S.same_and(Some{{c1}}, Some{{c2}}), Bool.and(c1, _)) : Bool}}
          {{==}}
''')
# value patterns, fully split: (name, [lines of nested match opening], term, kind)
def shapes(p, split_path=False):
    """(kind, list of (pattern-chain), term). A chain is a list of (scrutinee or None, pattern)."""
    out=[]
    out.append(('null',[f'A.cypher_null{{}}'],'A.cypher_null{}'))
    out.append(('boolT',['A.cypher_bool{True{}}'],'A.cypher_bool{True{}}'))
    out.append(('boolF',['A.cypher_bool{False{}}'],'A.cypher_bool{False{}}'))
    for n,k in [('integer',1),('float',1),('string',1),('bytes',1),('date',1),('time',2),('local_time',1),('local_datetime',2),('datetime',4),('duration',1),('point',1)]:
        fs=[f'{p}{i}' for i in range(k)]
        out.append((n,[f"A.cypher_{n}{{{', '.join('+'+x for x in fs)}}}"],f"A.cypher_{n}{{{', '.join(fs)}}}"))
    out.append(('listNil',[f'A.cypher_list{{+{p}l}}',(f'{p}l','Nil{}')],'A.cypher_list{Nil{}}'))
    out.append(('listCons',[f'A.cypher_list{{+{p}l}}',(f'{p}l',f'+{p}h <> +{p}t')],f'A.cypher_list{{{p}h <> {p}t}}'))
    out.append(('mapNil',[f'A.cypher_map{{+{p}m}}',(f'{p}m','Nil{}')],'A.cypher_map{Nil{}}'))
    out.append(('mapCons',[f'A.cypher_map{{+{p}m}}',(f'{p}m',f'+{p}e <> +{p}r'),(f'{p}e',f'A.cypher_map_entry{{+{p}k, +{p}v}}')],f'A.cypher_map{{A.cypher_map_entry{{{p}k, {p}v}} <> {p}r}}'))
    out.append(('node',[f'A.cypher_node{{+{p}n}}',(f'{p}n',f'A.cypher_node_value{{+{p}0, +{p}1, +{p}2}}')],f'A.cypher_node{{A.cypher_node_value{{{p}0, {p}1, {p}2}}}}'))
    out.append(('rel',[f'A.cypher_relationship{{+{p}n}}',(f'{p}n',f'A.cypher_relationship_value{{+{p}0, +{p}1, +{p}2, +{p}3, +{p}4}}')],f'A.cypher_relationship{{A.cypher_relationship_value{{{p}0, {p}1, {p}2, {p}3, {p}4}}}}'))
    if split_path:
        # R.value_eq opens the left path before it looks at the right value
        out.append(('pathNil',[f'A.cypher_path{{+{p}p}}',(f'{p}p','Nil{}')],'Nil{}'))
        out.append(('pathCons',[f'A.cypher_path{{+{p}p}}',(f'{p}p',f'+{p}h <> +{p}t')],f'{p}h <> {p}t'))
    else:
        out.append(('path',[f'A.cypher_path{{+{p}0}}'],f'A.cypher_path{{{p}0}}'))
    return out
def tree(var, shp, ind, leaf):
    """nested matches over the shapes of var; leaf(kind, term, indent) gives the body lines."""
    # group by first pattern
    groups={}
    order=[]
    for kind,chain,term in shp:
        if chain[0] not in groups: groups[chain[0]]=[]; order.append(chain[0])
        groups[chain[0]].append((kind,chain[1:],term))
    s=f"{ind}match {var}:\n"
    for first in order:
        s+=f"{ind}  case {first}:\n"
        s+=sub(groups[first], ind+'    ', leaf)
    return s
def sub(items, ind, leaf):
    if len(items)==1 and not items[0][1]:
        return leaf(items[0][0], items[0][2], ind)
    var=items[0][1][0][0]
    groups={}; order=[]
    for kind,chain,term in items:
        assert chain[0][0]==var
        pat=chain[0][1]
        if pat not in groups: groups[pat]=[]; order.append(pat)
        groups[pat].append((kind,chain[1:],term))
    s=f"{ind}match {var}:\n"
    for pat in order:
        s+=f"{ind}  case {pat}:\n"+sub(groups[pat], ind+'    ', leaf)
    return s

# ident_ok
s=f'''
def ident_ok(+x: {V}, +y: {V}) -> {{R.value_eq(x, y) == db(S.same_identifier(x, y), R.value_eq(x, y)) : Bool}}:
'''
def ident_leaf(kind, term, ind):
    if kind in ('node','rel'):
        return tree('y', shapes('y'), ind, lambda k,t,i: i+'{==}\n')
    return ind+'{==}\n'
s+=tree('x', shapes('x'), '  ', ident_leaf)
s+=f'''
def path_ok(xs: List<&2, {V}>, ys: List<&2, {V}>) -> {{R.value_eq(A.cypher_path{{xs}}, A.cypher_path{{ys}}) == db(S.same_path(xs, ys), R.value_eq(A.cypher_path{{xs}}, A.cypher_path{{ys}})) : Bool}}:
  match xs:
    case Nil{{}}:
      match ys:
        case Nil{{}}:
          {{==}}
        case y <> yr:
          {{==}}
    case +x <> +xr:
      match ys:
        case Nil{{}}:
          {{==}}
        case +y <> +yr:
          band_ok(S.same_identifier(x, y), S.same_path(xr, yr), R.value_eq(x, y), R.value_eq(A.cypher_path{{xr}}, A.cypher_path{{yr}}), ident_ok(x, y), path_ok(xr, yr))

def path_fin(s: {MB}, +g: Bool, h: {{g == db(s, g) : Bool}}) -> {{Some{{g}} == dt(S.same_truth(s), Some{{g}}) : {MB}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{c}}:
      match c:
        case True{{}}:
          %h : {{Some{{g}} == Some{{_}} : {MB}}}
          {{==}}
        case False{{}}:
          %h : {{Some{{g}} == Some{{_}} : {MB}}}
          {{==}}
'''
o.append(s)
# eq_ok
s=f'''
# --- [[a = b]] ----------------------------------------------------------------------

def eq_ok(+a: {V}, +b: {V}, inside: Bool) -> {{E.ternary_eq_in(a, b, inside) == dt(S.eq3(a, b, inside), E.ternary_eq_in(a, b, inside)) : {MB}}}:
'''
def inside(ind, t, f):
    return f"{ind}match inside:\n{ind}  case True{{}}:\n"+''.join(f"{ind}    {l}\n" for l in t)+f"{ind}  case False{{}}:\n"+''.join(f"{ind}    {l}\n" for l in f)
def eq_leaf_a(ka, ta, ind):
    if ka=='mapCons':
        # b's map is not split: the walk looks keys up in it
        shp=[x for x in shapes('y') if x[0] not in ('mapNil','mapCons')]
        i=[x[0] for x in shapes('y')].index('mapNil')
        shp.insert(i, ('map',['A.cypher_map{+ym}'],'A.cypher_map{ym}'))
    else:
        shp=shapes('y')
    def leaf(kb, tb_, ind):
        if (ka,kb) in (('integer','integer'),):
            return f"{ind}truth_ok(W.w_eq(x0, y0))\n"
        if (ka,kb) in (('string','string'),('node','node'),('rel','rel')):
            return f"{ind}truth_ok(String.eq(x0, y0))\n"
        if ka in ('pathNil','pathCons') and kb=='path':
            return f"{ind}path_fin(S.same_path({ta}, y0), R.value_eq(A.cypher_path{{{ta}}}, A.cypher_path{{y0}}), path_ok({ta}, y0))\n"
        if (ka,kb)==('listCons','listCons'):
            eh='E.ternary_eq_in(xh, yh, False{})'; et='E.ternary_eq_in(A.cypher_list{xt}, A.cypher_list{yt}, True{})'
            sh='S.eq3(xh, yh, False{})'; st='S.eq3(A.cypher_list{xt}, A.cypher_list{yt}, True{})'
            both=f"and_ok({sh}, {st}, {eh}, {et}, eq_ok(xh, yh, False{{}}), eq_ok(A.cypher_list{{xt}}, A.cypher_list{{yt}}, True{{}}))"
            return inside(ind,[both],[f"pick_ok(E.eq_same_length(xt, yt), S.same_length(xt, yt), E.ternary_and({eh}, {et}), S.both({sh}, {st}), length_ok(xt, yt), {both})"])
        if (ka,kb)==('mapNil','mapCons'):
            return inside(ind,['{==}'],['nil_ok(S.distinct_keys(A.cypher_map_entry{yk, yv} <> yr))'])
        if (ka,kb)==('mapCons','map'):
            eg='E.eq_key_value(xk, ym)'
            eh=f'E.ternary_eq_in(xv, {eg}, False{{}})'; et='E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{})'
            st='S.eq3(A.cypher_map{xr}, A.cypher_map{ym}, True{})'
            sh=lambda w: f'S.eq3(xv, {w}, False{{}})'
            G=f'E.ternary_and({eh}, {et})'
            Sx=lambda w: f'S.both({sh(w)}, {st})'
            both=f"and_ok({sh(eg)}, {st}, {eh}, {et}, eq_ok(xv, {eg}, False{{}}), eq_ok(A.cypher_map{{xr}}, A.cypher_map{{ym}}, True{{}}))"
            Lx='A.cypher_map_entry{xk, xv} <> xr'
            D=f'Bool.and(S.distinct_keys({Lx}), S.distinct_keys(ym))'
            ce=f'E.eq_same_keys({Lx}, ym)'; cs=f'S.same_keys({Lx}, ym)'
            lhs=f'Bool.pick({MB}, {ce}, {G}, Some{{False{{}}}})'
            return inside(ind,
                [f"%get_ok(xk, ym) : {{{G} == dt({Sx('_')}, {G}) : {MB}}}", both],
                [f"%get_ok(xk, ym) : {{{lhs} == dt(Bool.pick({MT}, {D}, Bool.pick({MT}, {cs}, {Sx('_')}, Some{{S.no{{}}}}), None{{}}), {lhs}) : {MB}}}",
                 f"map_ok({D}, {ce}, {cs}, {G}, {Sx(eg)}, same_keys_ok({Lx}, ym), {both})"])
        return ind+'{==}\n'
    return tree('b', shp, ind, leaf)
s+=tree('a', shapes('x', True), '  ', eq_leaf_a)
o.append(s)
s=f'''
def eq_fin(s: {MT}, +g: {MB}, h: {{g == dt(s, g) : {MB}}}) -> {{R.eval_ok{{E.ternary_value(False{{}}, g)}} == L.defined_as(S.answer(s), R.eval_ok{{E.ternary_value(False{{}}, g)}}) : {EV}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{t}}:
      match t:
'''
for t,b,_ in TRUTHS:
    s+=f"        case {t}:\n          %Equal.sym({MB}, g, {b}, h) : {{R.eval_ok{{E.ternary_value(False{{}}, _)}} == L.defined_as(S.answer(Some{{{t}}}), R.eval_ok{{E.ternary_value(False{{}}, _)}}) : {EV}}}\n          {{==}}\n"
s+=f'''
def eq_value(+a: {V}, +b: {V}) -> {{E.apply_binary(A.binary_eq{{}}, a, b) == L.defined_as(S.v_eq(a, b), E.apply_binary(A.binary_eq{{}}, a, b)) : {EV}}}:
  eq_fin(S.eq3(a, b, False{{}}), E.ternary_eq_in(a, b, False{{}}), eq_ok(a, b, False{{}}))

# --- [[a <> b]] ---------------------------------------------------------------------

def neq_fin(s: {MT}, +g: {MB}, h: {{g == dt(s, g) : {MB}}}) -> {{R.eval_ok{{E.ternary_value(True{{}}, g)}} == L.defined_as(S.answer(S.negated(s)), R.eval_ok{{E.ternary_value(True{{}}, g)}}) : {EV}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{t}}:
      match t:
'''
for t,b,_ in TRUTHS:
    s+=f"        case {t}:\n          %Equal.sym({MB}, g, {b}, h) : {{R.eval_ok{{E.ternary_value(True{{}}, _)}} == L.defined_as(S.answer(S.negated(Some{{{t}}})), R.eval_ok{{E.ternary_value(True{{}}, _)}}) : {EV}}}\n          {{==}}\n"
s+=f'''
def neq_value(+a: {V}, +b: {V}) -> {{E.apply_binary(A.binary_neq{{}}, a, b) == L.defined_as(S.v_neq(a, b), E.apply_binary(A.binary_neq{{}}, a, b)) : {EV}}}:
  neq_fin(S.eq3(a, b, False{{}}), E.ternary_eq_in(a, b, False{{}}), eq_ok(a, b, False{{}}))

# --- [[a IN b]] ---------------------------------------------------------------------
# The evaluator walks the list with an accumulator (saw: one comparison was
# null so far); the semantics folds from the right. in_ok is the walk from
# any accumulator, f in in_step the walk over the rest of the list.

def in_step(
  s: {MT}, sr: {MT}, saw: Bool, +g: {MB}, f: Bool -> {V},
  h: {{g == dt(s, g) : {MB}}},
  ih_null: {{f(True{{}}) == dv(S.either(Some{{S.unknown{{}}}}, sr), f(True{{}})) : {V}}},
  ih_none: {{f(False{{}}) == dv(S.either(Some{{S.no{{}}}}, sr), f(False{{}})) : {V}}}
) -> {{Bool.pick({V}, E.ternary_is_true(g), A.cypher_bool{{True{{}}}}, f(Bool.or(saw, E.ternary_is_unknown(g)))) == dv(S.either(Some{{sawt(saw)}}, S.either(s, sr)), Bool.pick({V}, E.ternary_is_true(g), A.cypher_bool{{True{{}}}}, f(Bool.or(saw, E.ternary_is_unknown(g))))) : {V}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{t}}:
      match t:
'''
for t,b,_ in TRUTHS:
    s+=f"        case {t}:\n          match sr:\n            case None{{}}:\n              {{==}}\n            case Some{{tr}}:\n              match tr:\n"
    for tr,_,_ in TRUTHS:
        s+=f"                case {tr}:\n                  match saw:\n"
        for saw in ('True{}','False{}'):
            lhs=f"Bool.pick({V}, E.ternary_is_true(_), A.cypher_bool{{True{{}}}}, f(Bool.or({saw}, E.ternary_is_unknown(_))))"
            s+=f"                    case {saw}:\n"
            s+=f"                      %Equal.sym({MB}, g, {b}, h) : {{{lhs} == dv(S.either(Some{{sawt({saw})}}, S.either(Some{{{t}}}, Some{{{tr}}})), {lhs}) : {V}}}\n"
            if t=='S.yes{}': fin='{==}'
            elif t=='S.unknown{}': fin='ih_null'
            else: fin='ih_null' if saw=='True{}' else 'ih_none'
            s+=f"                      {fin}\n"
s+=f'''
def in_ok(items: List<&2, {V}>, +needle: {V}, saw: Bool) -> {{E.membership_go(needle, items, saw) == dv(S.either(Some{{sawt(saw)}}, S.in3(needle, items)), E.membership_go(needle, items, saw)) : {V}}}:
  match items:
    case Nil{{}}:
      match saw:
        case True{{}}:
          {{==}}
        case False{{}}:
          {{==}}
    case +item <> +rest:
      in_step(S.eq3(needle, item, False{{}}), S.in3(needle, rest), saw, E.ternary_eq_in(needle, item, False{{}}), sw => E.membership_go(needle, rest, sw), eq_ok(needle, item, False{{}}), in_ok(rest, needle, True{{}}), in_ok(rest, needle, False{{}}))

def in_fin(m: {MT}, +got: {V}, h: {{got == dv(S.either(Some{{S.no{{}}}}, m), got) : {V}}}) -> {{R.eval_ok{{got}} == L.defined_as(S.answer(m), R.eval_ok{{got}}) : {EV}}}:
  match m:
    case None{{}}:
      {{==}}
    case Some{{t}}:
      match t:
'''
for t,_,v in TRUTHS:
    s+=f"        case {t}:\n          Equal.cong({V}, {EV}, x => R.eval_ok{{x}}, got, {v}, h)\n"
s+=f'''
def in_value(+a: {V}, +b: {V}) -> {{E.apply_binary(A.binary_in{{}}, a, b) == L.defined_as(S.v_in(a, b), E.apply_binary(A.binary_in{{}}, a, b)) : {EV}}}:
  match b:
'''
for n,k in [('null',0),('bool',1),('integer',1),('float',1),('string',1),('bytes',1),('date',1),('time',2),('local_time',1),('local_datetime',2),('datetime',4),('duration',1),('point',1),('list',1),('map',1),('node',1),('relationship',1),('path',1)]:
    fs=[f'y{i}' for i in range(k)]
    s+=f"    case A.cypher_{n}{{{', '.join('+'+x for x in fs)}}}:\n"
    s+="      in_fin(S.in3(a, y0), E.membership_go(a, y0, False{}), in_ok(y0, a, False{}))\n" if n=='list' else "      {==}\n"
o.append(s)
open(sys.argv[1],'w').write(''.join(o))
