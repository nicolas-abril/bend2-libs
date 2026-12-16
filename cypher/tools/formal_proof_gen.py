"""Writes the case analyses of FormalProof.bend: everything after its
"# --- fuel" line (the lemmas above it are written by hand and kept).

    python3 cypher/tools/formal_proof_gen.py cypher/FormalProof.bend

A lemma there splits a value into its 18 constructors (19 with the two
Booleans), and a binary operator both of its operands, so the cases are
generated; each is closed by evaluation ({==}), by a rewrite with the
operand's hypothesis, or by a lemma. Check with `bend cypher/FormalProof.bend`
(add --verdict for the kernel).
"""
import sys
EV='R.CypherEval<A.CypherValue>'; MV='Maybe<&2, A.CypherValue>'; ENV='List<&2, R.CypherBinding>'
CTX='+f: Nat, +db: R.CypherDatabase, +u: '+ENV+', +params: '+ENV
vals=[('cypher_null',0),('cypher_bool',1),('cypher_integer',1),('cypher_float',1),('cypher_string',1),('cypher_bytes',1),('cypher_date',1),('cypher_time',2),('cypher_local_time',1),('cypher_local_datetime',2),('cypher_datetime',4),('cypher_duration',1),('cypher_point',1),('cypher_list',1),('cypher_map',1),('cypher_node',1),('cypher_relationship',1),('cypher_path',1)]
def pats(p, split_bool=True):
    out=[]
    for n,k in vals:
        if n=='cypher_bool' and split_bool:
            out+=[('A.cypher_bool{True{}}','A.cypher_bool{True{}}'),('A.cypher_bool{False{}}','A.cypher_bool{False{}}')]
        else:
            fs=[f'{p}{i}' for i in range(k)]
            out.append((f"A.{n}{{{', '.join('+'+x for x in fs)}}}", f"A.{n}{{{', '.join(fs)}}}"))
    return out
def vmatch(var, body, ind):
    return f"{ind}match {var}:\n"+''.join(f"{ind}  case {p}:\n{ind}    {body}\n" for p,_ in pats('x',False))
o=[]
o.append(f'''# --- fuel ------------------------------------------------------------------------

def add_succ(a: Nat, -b: Nat) -> {{Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      %add_succ(p, b) : {{1n+Nat.add(p, 1n+b) == 1n+_ : Nat}}
      {{==}}

def add_succ3(a: Nat, +b: Nat) -> {{Nat.add(a, 3n+b) == 3n+Nat.add(a, b) : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      %add_succ3(p, b) : {{1n+Nat.add(p, 3n+b) == 1n+_ : Nat}}
      {{==}}

def add_zero(a: Nat) -> {{Nat.add(a, 0n) == a : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      %add_zero(p) : {{1n+Nat.add(p, 0n) == 1n+_ : Nat}}
      {{==}}

def add_comm(a: Nat, +b: Nat) -> {{Nat.add(a, b) == Nat.add(b, a) : Nat}}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ(b, p)) : {{1n+Nat.add(p, b) == _ : Nat}}
      %add_comm(p, b) : {{1n+Nat.add(p, b) == 1n+_ : Nat}}
      {{==}}

def add_assoc(a: Nat, +b: Nat, +c: Nat) -> {{Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      %add_assoc(p, b, c) : {{1n+Nat.add(p, Nat.add(b, c)) == 1n+_ : Nat}}
      {{==}}

# the left operand's fuel within a binary operator's
def fuel_left(+nl: Nat, +nr: Nat, +k: Nat) -> {{Nat.add(nl, 3n+Nat.add(nr, k)) == 3n+Nat.add(Nat.add(nl, nr), k) : Nat}}:
  %add_assoc(nl, nr, k) : {{Nat.add(nl, 3n+Nat.add(nr, k)) == 3n+_ : Nat}}
  add_succ3(nl, Nat.add(nr, k))

# the right operand's
def fuel_right(+nl: Nat, +nr: Nat, +k: Nat) -> {{Nat.add(nr, 1n+Nat.add(nl, k)) == 1n+Nat.add(Nat.add(nl, nr), k) : Nat}}:
  %add_comm(nr, nl) : {{Nat.add(nr, 1n+Nat.add(nl, k)) == 1n+Nat.add(_, k) : Nat}}
  %add_assoc(nr, nl, k) : {{Nat.add(nr, 1n+Nat.add(nl, k)) == 1n+_ : Nat}}
  add_succ(nr, Nat.add(nl, k))

# e evaluated with fuel f
def go(f: Nat, db: R.CypherDatabase, u: {ENV}, params: {ENV}, e: A.CypherExpr) -> {EV}:
  E.eval_go(f, db, u, params, E.eval_expr_mode{{e}})

# the claim for e with fuel f
def Ok(+f: Nat, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +e: A.CypherExpr) -> Type:
  {{go(f, db, u, params, e) == L.defined_as(F.sem(e, db, u), go(f, db, u, params, e)) : {EV}}}

# the claim with the fuel an operator's steps leave its operands
def up1(+e: A.CypherExpr, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +k: Nat, h: Ok(Nat.add(L.need(e), 1n+k), db, u, params, e)) -> Ok(1n+Nat.add(L.need(e), k), db, u, params, e):
  %add_succ(L.need(e), k) : Ok(_, db, u, params, e)
  h

def up_left(+e: A.CypherExpr, +nr: Nat, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +k: Nat, h: Ok(Nat.add(L.need(e), 3n+Nat.add(nr, k)), db, u, params, e)) -> Ok(3n+Nat.add(Nat.add(L.need(e), nr), k), db, u, params, e):
  %fuel_left(L.need(e), nr, k) : Ok(_, db, u, params, e)
  h

def up_right(+e: A.CypherExpr, +nl: Nat, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +k: Nat, h: Ok(Nat.add(L.need(e), 1n+Nat.add(nl, k)), db, u, params, e)) -> Ok(1n+Nat.add(Nat.add(nl, L.need(e)), k), db, u, params, e):
  %fuel_right(nl, L.need(e), k) : Ok(_, db, u, params, e)
  h
''')
def unary_lemma(name, expr, mode, sfun, impl, extra='', vargs='', vlemma=None):
    vl = vlemma if vlemma is not None else f"def {name}_value(+v: A.CypherValue) -> {{{impl} == L.defined_as({sfun[1]}, {impl}) : {EV}}}:\n{vmatch('v','{==}','  ')}"
    return vl+f'''
def {name}(
  {CTX}, +arg: A.CypherExpr,{extra}
  +s: {MV},
  +ih: {{go(1n+f, db, u, params, arg) == L.defined_as(s, go(1n+f, db, u, params, arg)) : {EV}}}
) -> {{go(2n+f, db, u, params, {expr}) == L.defined_as(F.on1(s, {sfun[0]}), go(2n+f, db, u, params, {expr})) : {EV}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
      %Equal.sym({EV}, go(1n+f, db, u, params, arg), R.eval_ok{{v}}, ih) : {{E.eval_go(1n+f, db, u, params, {mode}) == L.defined_as({sfun[1]}, E.eval_go(1n+f, db, u, params, {mode})) : {EV}}}
      {name}_value(v{vargs})
'''
o.append(f'''# fuel c + f, as the steps of an operator leave it to its operands
def add_swap(a: Nat, +c: Nat, -b: Nat) -> {{Nat.add(a, Nat.add(c, b)) == Nat.add(c, Nat.add(a, b)) : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, Nat.add(c, b)), Nat.add(c, Nat.add(p, b)), add_swap(p, c, b)) : {{1n+_ == Nat.add(c, 1n+Nat.add(p, b)) : Nat}}
      Equal.sym(Nat, Nat.add(c, 1n+Nat.add(p, b)), 1n+Nat.add(c, Nat.add(p, b)), add_succ(c, Nat.add(p, b)))

def ar2l(+a: Nat, +b: Nat, +k: Nat, +c: Nat) -> {{Nat.add(a, Nat.add(c, Nat.add(b, k))) == Nat.add(c, Nat.add(Nat.add(a, b), k)) : Nat}}:
  %add_assoc(a, b, k) : {{Nat.add(a, Nat.add(c, Nat.add(b, k))) == Nat.add(c, _) : Nat}}
  add_swap(a, c, Nat.add(b, k))

def ar2r(+a: Nat, +b: Nat, +k: Nat, +c: Nat) -> {{Nat.add(b, Nat.add(c, Nat.add(a, k))) == Nat.add(c, Nat.add(Nat.add(a, b), k)) : Nat}}:
  %add_comm(b, a) : {{Nat.add(b, Nat.add(c, Nat.add(a, k))) == Nat.add(c, Nat.add(_, k)) : Nat}}
  ar2l(b, a, k, c)

def ar3a(+a: Nat, +b: Nat, +d: Nat, +k: Nat, +c: Nat) -> {{Nat.add(a, Nat.add(c, Nat.add(b, Nat.add(d, k)))) == Nat.add(c, Nat.add(Nat.add(Nat.add(a, b), d), k)) : Nat}}:
  %add_assoc(Nat.add(a, b), d, k) : {{Nat.add(a, Nat.add(c, Nat.add(b, Nat.add(d, k)))) == Nat.add(c, _) : Nat}}
  ar2l(a, b, Nat.add(d, k), c)

def ar3b(+a: Nat, +b: Nat, +d: Nat, +k: Nat, +c: Nat) -> {{Nat.add(b, Nat.add(c, Nat.add(a, Nat.add(d, k)))) == Nat.add(c, Nat.add(Nat.add(Nat.add(a, b), d), k)) : Nat}}:
  %add_assoc(Nat.add(a, b), d, k) : {{Nat.add(b, Nat.add(c, Nat.add(a, Nat.add(d, k)))) == Nat.add(c, _) : Nat}}
  ar2r(a, b, Nat.add(d, k), c)

# the claim for e at fuel g is the claim at an equal fuel
def recast(+e: A.CypherExpr, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +g: Nat, +g2: Nat, +hf: {{g == g2 : Nat}}, h: Ok(g, db, u, params, e)) -> Ok(g2, db, u, params, e):
  %hf : Ok(_, db, u, params, e)
  h
''')
o.append('# --- NOT, IS NULL, IS NOT NULL ---------------------------------------------------\n')
o.append(unary_lemma('not_ok','A.expr_unary{A.unary_not{}, arg}','E.eval_unary_after{_, A.unary_not{}}',('F.v_not','F.v_not(v)'),'E.apply_unary(A.unary_not{}, v)'))
for nm,op,neg,impl in [('is_null_ok','binary_is_null','False{}','R.eval_ok{A.cypher_bool{E.is_null(v)}}'),('is_not_null_ok','binary_is_not_null','True{}','R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}}')]:
    o.append(unary_lemma(nm,f'A.expr_binary{{A.{op}{{}}, arg, other}}',f'E.eval_is_null_after{{_, {neg}}}',(f'v => F.v_is_null({neg}, v)',f'F.v_is_null({neg}, v)'),impl,' +other: A.CypherExpr,'))
# Binary operators that do not short-circuit: the evaluator applies
# E.apply_binary to both values, so each needs only a lemma about values,
#   def LEMMA(+a, +b) -> {E.apply_binary(A.binary_OP{}, a, b) == L.defined_as(SPEC(a, b), E.apply_binary(A.binary_OP{}, a, b)) : ...}
# (op, the semantics' function, the lemma)
VALUE_OPS=[('xor','F.v_xor','xor_value'),('starts_with','FS.v_starts_with','SP.starts_with_value'),('ends_with','FS.v_ends_with','SP.ends_with_value'),('contains','FS.v_contains','SP.contains_value')]+[(o,f'FO.v_{o}',f'OP.{o}_value') for o in ('lt','le','gt','ge')]+[(o,f'FQ.v_{o}',f'QP.{o}_value') for o in ('eq','neq','in')]
o.append('# --- OR, AND ---------------------------------------------------------------------\n')
for nm,op,vf,short in [('or_ok','binary_or','F.v_or','A.cypher_bool{True{}}'),('and_ok','binary_and','F.v_and','A.cypher_bool{False{}}')]:
    ex=f'A.expr_binary{{A.{op}{{}}, left, right}}'
    md0=f'E.eval_binary_left_after{{_, A.{op}{{}}, right}}'
    md1=f'E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{{R.eval_ok{{a}}, A.{op}{{}}, right}})'
    s=f'''def {nm}_rest(
  {CTX}, +right: A.CypherExpr,
  +sr: {MV}, +a: A.CypherValue,
  +hr: {{go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : {EV}}}
) -> {{{md1} == L.defined_as(F.on2({vf}, Some{{a}}, sr), {md1}) : {EV}}}:
  match sr:
    case None{{}}:
      {{==}}
    case Some{{+b}}:
      match b:
'''
    for pb,tb in pats('y'):
        s+=f"        case {pb}:\n          match a:\n"
        for pa,ta in pats('x'):
            s+=f"            case {pa}:\n"
            if ta==short:
                s+="              {==}\n"
            else:
                md=f'E.eval_binary_apply_after{{_, A.{op}{{}}, {ta}}}'
                s+=f"              %Equal.sym({EV}, go(1n+f, db, u, params, right), R.eval_ok{{{tb}}}, hr) : {{E.eval_go(1n+f, db, u, params, {md}) == L.defined_as({vf}({ta}, {tb}), E.eval_go(1n+f, db, u, params, {md})) : {EV}}}\n              {{==}}\n"
    s+=f'''
def {nm}(
  {CTX}, +left: A.CypherExpr, +right: A.CypherExpr,
  +sl: {MV}, +sr: {MV},
  +hl: {{go(3n+f, db, u, params, left) == L.defined_as(sl, go(3n+f, db, u, params, left)) : {EV}}},
  +hr: {{go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : {EV}}}
) -> {{go(4n+f, db, u, params, {ex}) == L.defined_as(F.on2({vf}, sl, sr), go(4n+f, db, u, params, {ex})) : {EV}}}:
  match sl:
    case None{{}}:
      {{==}}
    case Some{{+a}}:
      %Equal.sym({EV}, go(3n+f, db, u, params, left), R.eval_ok{{a}}, hl) : {{E.eval_go(3n+f, db, u, params, {md0}) == L.defined_as(F.on2({vf}, Some{{a}}, sr), E.eval_go(3n+f, db, u, params, {md0})) : {EV}}}
      {nm}_rest(f, db, u, params, right, sr, a, hr)
'''
    o.append(s)

o.append('# --- binary operators on two values -------------------------------------------------\n')
s=f'''def xor_value(+a: A.CypherValue, +b: A.CypherValue) -> {{E.apply_binary(A.binary_xor{{}}, a, b) == L.defined_as(F.v_xor(a, b), E.apply_binary(A.binary_xor{{}}, a, b)) : {EV}}}:
  match a:
'''
for pa,ta in pats('x'):
    s+=f"    case {pa}:\n      match b:\n"+''.join(f"        case {pb}:\n          {{==}}\n" for pb,tb in pats('y'))
o.append(s)
for op,vf,lem in VALUE_OPS:
    on2=(lambda x,y: f'F.in_of({x}, {y})') if op=='in' else (lambda x,y,vf=vf: f'F.on2({vf}, {x}, {y})')
    ex=f'A.expr_binary{{A.binary_{op}{{}}, left, right}}'
    md0=f'E.eval_binary_left_after{{_, A.binary_{op}{{}}, right}}'
    md1=f'E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{{R.eval_ok{{a}}, A.binary_{op}{{}}, right}})'
    s=f'''def {op}_rest(
  {CTX}, +right: A.CypherExpr,
  +sr: {MV}, +a: A.CypherValue,
  +hr: {{go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : {EV}}}
) -> {{{md1} == L.defined_as({on2('Some{a}','sr')}, {md1}) : {EV}}}:
  match sr:
    case None{{}}:
      {{==}}
    case Some{{+b}}:
      match a:
'''
    for pa,ta in pats('x'):
        md=f'E.eval_binary_apply_after{{_, A.binary_{op}{{}}, {ta}}}'
        s+=f"        case {pa}:\n          %Equal.sym({EV}, go(1n+f, db, u, params, right), R.eval_ok{{b}}, hr) : {{E.eval_go(1n+f, db, u, params, {md}) == L.defined_as({vf}({ta}, b), E.eval_go(1n+f, db, u, params, {md})) : {EV}}}\n          {lem}({ta}, b)\n"
    s+=f'''
def {op}_ok(
  {CTX}, +left: A.CypherExpr, +right: A.CypherExpr,
  +sl: {MV}, +sr: {MV},
  +hl: {{go(3n+f, db, u, params, left) == L.defined_as(sl, go(3n+f, db, u, params, left)) : {EV}}},
  +hr: {{go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : {EV}}}
) -> {{go(4n+f, db, u, params, {ex}) == L.defined_as({on2('sl','sr')}, go(4n+f, db, u, params, {ex})) : {EV}}}:
  match sl:
    case None{{}}:
      {{==}}
    case Some{{+a}}:
      %Equal.sym({EV}, go(3n+f, db, u, params, left), R.eval_ok{{a}}, hl) : {{E.eval_go(3n+f, db, u, params, {md0}) == L.defined_as({on2('Some{a}','sr')}, E.eval_go(3n+f, db, u, params, {md0})) : {EV}}}
      {op}_rest(f, db, u, params, right, sr, a, hr)
'''
    o.append(s)

o.append('# --- e[e\'] and slices ----------------------------------------------------------------\n')
MM='Maybe<&2, Maybe<&2, W.W64>>'
OM='E.slice_bound_omitted{}'
def stage0(b, start, stop): return f'E.eval_slice_stage{{{b}, {start}, {stop}, None{{}}, 0, {OM}, {OM}, {OM}}}'
def after(start, stop, stage, sv): return f'E.eval_slice_after{{_, b, {start}, {stop}, None{{}}, {stage}, {sv}, {OM}, {OM}}}'
def eqn(fuel, mode, spec): return f'{{E.eval_go({fuel}, db, u, params, {mode}) == L.defined_as({spec}, E.eval_go({fuel}, db, u, params, {mode})) : {EV}}}'
def hyp(name, fuel, e, s): return f'+{name}: {{go({fuel}, db, u, params, {e}) == L.defined_as({s}, go({fuel}, db, u, params, {e})) : {EV}}}'
def others(ind, var, int_body):
    s=f"{ind}match {var}:\n"
    for p,t in pats('n',False):
        s+=f"{ind}  case {p}:\n"+(int_body if 'cypher_integer{' in p else f"{ind}    {{==}}\n")
    return s
IX='A.expr_index{base, index}'
o.append(f'''def index_rest(
  {CTX}, +index: A.CypherExpr,
  +si: {MV}, +b: A.CypherValue,
  {hyp('hi','1n+f','index','si')}
) -> {eqn('2n+f','E.eval_index_base_after{R.eval_ok{b}, index}','F.on2(FI.v_index, Some{b}, si)')}:
  match si:
    case None{{}}:
      {{==}}
    case Some{{+i}}:
      %Equal.sym({EV}, go(1n+f, db, u, params, index), R.eval_ok{{i}}, hi) : {eqn('1n+f','E.eval_index_after{_, b}','FI.v_index(b, i)')}
      IP.index_value(b, i)

def index_ok(
  {CTX}, +base: A.CypherExpr, +index: A.CypherExpr,
  +sb: {MV}, +si: {MV},
  {hyp('hb','2n+f','base','sb')},
  {hyp('hi','1n+f','index','si')}
) -> {{go(3n+f, db, u, params, {IX}) == L.defined_as(F.on2(FI.v_index, sb, si), go(3n+f, db, u, params, {IX})) : {EV}}}:
  match sb:
    case None{{}}:
      {{==}}
    case Some{{+b}}:
      %Equal.sym({EV}, go(2n+f, db, u, params, base), R.eval_ok{{b}}, hb) : {eqn('2n+f','E.eval_index_base_after{_, index}','F.on2(FI.v_index, Some{b}, si)')}
      index_rest(f, db, u, params, index, si, b, hi)

# the base's value, where it has one
def sl_val(s: {MV}) -> A.CypherValue:
  match s:
    case None{{}}:
      A.cypher_null{{}}
    case Some{{v}}:
      v

# a slice, from the stages that follow its base's value
def slice_base(
  {CTX}, +base: A.CypherExpr, +start: Maybe<&2, A.CypherExpr>, +stop: Maybe<&2, A.CypherExpr>,
  +sb: {MV}, +s: {MM}, +t: {MM},
  {hyp('hb','1n+f','base','sb')},
  +h2: {eqn('f', stage0('sl_val(sb)','start','stop'), 'F.sl(Some{sl_val(sb)}, s, t)')}
) -> {{go(2n+f, db, u, params, A.expr_slice{{base, start, stop, None{{}}}}) == L.defined_as(F.sl(sb, s, t), go(2n+f, db, u, params, A.expr_slice{{base, start, stop, None{{}}}})) : {EV}}}:
  match sb:
    case None{{}}:
      {{==}}
    case Some{{+b}}:
      %Equal.sym({EV}, go(1n+f, db, u, params, base), R.eval_ok{{b}}, hb) : {eqn('1n+f','E.eval_slice_base_after{_, start, stop, None{}}','F.sl(Some{b}, s, t)')}
      h2

def slice_nn({CTX}, +b: A.CypherValue) -> {eqn('4n+f', stage0('b','None{}','None{}'), 'F.sl(Some{b}, Some{None{}}, Some{None{}})')}:
  IP.slice_value(b, None{{}}, None{{}})

def slice_sn(
  {CTX}, +b: A.CypherValue, +es: A.CypherExpr, +ss: {MV},
  {hyp('hs','4n+f','es','ss')}
) -> {eqn('6n+f', stage0('b','Some{es}','None{}'), 'F.sl(Some{b}, F.int_of(ss), Some{None{}})')}:
  match ss:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
'''+others('      ','v',f'''        %Equal.sym({EV}, go(4n+f, db, u, params, es), R.eval_ok{{A.cypher_integer{{n0}}}}, hs) : {eqn('4n+f', after('Some{es}','None{}',1,OM), 'F.sl(Some{b}, Some{Some{n0}}, Some{None{}})')}
        IP.slice_value(b, Some{{n0}}, None{{}})
''')+f'''
def slice_ns(
  {CTX}, +b: A.CypherValue, +et: A.CypherExpr, +st: {MV},
  {hyp('ht','3n+f','et','st')}
) -> {eqn('6n+f', stage0('b','None{}','Some{et}'), 'F.sl(Some{b}, Some{None{}}, F.int_of(st))')}:
  match st:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
'''+others('      ','v',f'''        %Equal.sym({EV}, go(3n+f, db, u, params, et), R.eval_ok{{A.cypher_integer{{n0}}}}, ht) : {eqn('3n+f', after('None{}','Some{et}',2,OM), 'F.sl(Some{b}, Some{None{}}, Some{Some{n0}})')}
        IP.slice_value(b, None{{}}, Some{{n0}})
''')+f'''
def slice_ss2(
  {CTX}, +b: A.CypherValue, +es: A.CypherExpr, +et: A.CypherExpr, +st: {MV}, +ns: W.W64,
  {hyp('hs','6n+f','es','Some{A.cypher_integer{ns}}')},
  {hyp('ht','3n+f','et','st')}
) -> {eqn('8n+f', stage0('b','Some{es}','Some{et}'), 'F.sl(Some{b}, Some{Some{ns}}, F.int_of(st))')}:
  match st:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
'''+others('      ','v',f'''        %Equal.sym({EV}, go(6n+f, db, u, params, es), R.eval_ok{{A.cypher_integer{{ns}}}}, hs) : {eqn('6n+f', after('Some{es}','Some{et}',1,OM), 'F.sl(Some{b}, Some{Some{ns}}, Some{Some{n0}})')}
        %Equal.sym({EV}, go(3n+f, db, u, params, et), R.eval_ok{{A.cypher_integer{{n0}}}}, ht) : {eqn('3n+f', after('Some{es}','Some{et}',2,'E.slice_bound_of(ns)'), 'F.sl(Some{b}, Some{Some{ns}}, Some{Some{n0}})')}
        IP.slice_value(b, Some{{ns}}, Some{{n0}})
''')+f'''
def slice_ss(
  {CTX}, +b: A.CypherValue, +es: A.CypherExpr, +et: A.CypherExpr, +ss: {MV}, +st: {MV},
  {hyp('hs','6n+f','es','ss')},
  {hyp('ht','3n+f','et','st')}
) -> {eqn('8n+f', stage0('b','Some{es}','Some{et}'), 'F.sl(Some{b}, F.int_of(ss), F.int_of(st))')}:
  match ss:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
'''+others('      ','v','        slice_ss2(f, db, u, params, b, es, et, st, n0, hs, ht)\n'))

o.append('# --- e.k ---------------------------------------------------------------------------\n')
pv=f'''def prop_found(m: {MV}) -> {EV}:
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

def property_ok_value(+v: A.CypherValue, +name: String) -> {{E.property_value(v, name) == L.defined_as(F.v_key(v, name), E.property_value(v, name)) : {EV}}}:
  match v:
'''
for p,t in pats('x',False):
    alive='prop_alive(String.starts_with(id, "deleted:"), E.deleted_entity_access(), prop_found(R.map_get(name, properties)), F.pairs_get(name, properties), prop_map(name, properties))'
    if 'cypher_node{' in p:
        pv+="    case A.cypher_node{A.cypher_node_value{+id, labels, +properties}}:\n      "+alive+"\n"
    elif 'cypher_relationship{' in p:
        pv+="    case A.cypher_relationship{A.cypher_relationship_value{+id, kind, start, end, +properties}}:\n      "+alive+"\n"
    else:
        pv+=f"    case {p}:\n      "+("prop_map(name, x0)" if 'cypher_map{' in p else "{==}")+"\n"
o.append(unary_lemma('property_ok','A.expr_property{arg, name}','E.eval_property_after{_, name}',('v => F.v_key(v, name)','F.v_key(v, name)'),'',' +name: String,',', name',pv))

o.append('# --- explicit lists and maps ----------------------------------------------------\n')
o.append('''def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p
''')
for kind in ('list','map','fn'):
    isl = kind!='map'
    T = 'A.CypherValue' if isl else 'A.CypherMapEntry'
    XT = 'A.CypherExpr' if isl else 'A.CypherMapEntryExpr'
    con = 'A.cypher_list' if isl else 'A.cypher_map'
    ex = 'A.expr_list' if isl else 'A.expr_map'
    items = 'E.eval_list_items' if isl else 'E.eval_map_items'
    nL = f'L.need({ex}{{rest}})'
    XP = ''
    if kind=='fn':
        nL = 'L.need(A.expr_function{name, rest, distinct})'
        XP = ' +name: String, +distinct: Bool,'
    if kind!='fn': o.append(f'''# the {kind} a rest of items makes, after the items already evaluated (acc,
# the last first)
def {kind}_onto(+acc: List<&2, {T}>, s: {MV}) -> {MV}:
  match s:
    case None{{}}:
      None{{}}
    case Some{{w}}:
      match w:
        case {con}{{ws}}:
          Some{{{con}{{List.reverse.go(&2, {T}, acc, ws)}}}}
        case +other:
          Some{{other}}

def {kind}_onto_nil(s: {MV}) -> {{{kind}_onto(Nil{{}}, s) == s : {MV}}}:
  match s:
    case None{{}}:
      {{==}}
    case Some{{w}}:
{vmatch('w','{==}','      ')}
''')
    XA = 'name, distinct, ' if kind=='fn' else ''
    o.append(f'''def {kind}_pos({XP.strip()} rest: List<&2, {XT}>, -K: Nat) -> {{Nat.add({nL}, K) == 1n+pred(Nat.add({nL}, K)) : Nat}}:
  match rest:
    case Nil{{}}:
      {{==}}
    case {'item' if isl else 'A.cypher_map_entry_expr{key, value}'} <> more:
      {{==}}

# the fuel of a {kind}'s items step, and of its first item
def {kind}_fuel({XP.strip()} +ni: Nat, +rest: List<&2, {XT}>, +k: Nat) -> {{2n+pred(Nat.add({nL}, Nat.add(ni, k))) == 1n+Nat.add(Nat.add(ni, {nL}), k) : Nat}}:
  %add_comm({nL}, ni) : {{2n+pred(Nat.add({nL}, Nat.add(ni, k))) == 1n+Nat.add(_, k) : Nat}}
  %add_assoc({nL}, ni, k) : {{2n+pred(Nat.add({nL}, Nat.add(ni, k))) == 1n+_ : Nat}}
  Equal.cong(Nat, Nat, z => 1n+z, 1n+pred(Nat.add({nL}, Nat.add(ni, k))), Nat.add({nL}, Nat.add(ni, k)), Equal.sym(Nat, Nat.add({nL}, Nat.add(ni, k)), 1n+pred(Nat.add({nL}, Nat.add(ni, k))), {kind}_pos({XA}rest, Nat.add(ni, k))))

def {kind}_item_fuel({XP.strip()} +ni: Nat, +rest: List<&2, {XT}>, +k: Nat) -> {{Nat.add(ni, Nat.add({nL}, k)) == 1n+pred(Nat.add({nL}, Nat.add(ni, k))) : Nat}}:
  %{kind}_pos({XA}rest, Nat.add(ni, k)) : {{Nat.add(ni, Nat.add({nL}, k)) == _ : Nat}}
  %Equal.sym(Nat, Nat.add({nL}, Nat.add(ni, k)), Nat.add(Nat.add({nL}, ni), k), add_assoc({nL}, ni, k)) : {{Nat.add(ni, Nat.add({nL}, k)) == _ : Nat}}
  %Equal.sym(Nat, Nat.add({nL}, ni), Nat.add(ni, {nL}), add_comm({nL}, ni)) : {{Nat.add(ni, Nat.add({nL}, k)) == Nat.add(_, k) : Nat}}
  add_assoc(ni, {nL}, k)

def {kind}_up_item({XP.strip()} +e: A.CypherExpr, +rest: List<&2, {XT}>, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +k: Nat, h: Ok(Nat.add(L.need(e), Nat.add({nL}, k)), db, u, params, e)) -> Ok(1n+pred(Nat.add({nL}, Nat.add(L.need(e), k))), db, u, params, e):
  %{kind}_item_fuel({XA}L.need(e), rest, k) : Ok(_, db, u, params, e)
  h
''')
o.append(f'''# the items evaluated so far, with the next one's value if it has one
def list_acc(s: {MV}, +acc: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match s:
    case None{{}}:
      acc
    case Some{{v}}:
      v <> acc

def map_acc(s: {MV}, +key: String, +acc: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match s:
    case None{{}}:
      acc
    case Some{{v}}:
      A.cypher_map_entry{{key, v}} <> acc

def list_step2(
  {CTX}, +rest: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherValue>,
  +sr: {MV}, +v: A.CypherValue,
  +hr: {{E.eval_go(f, db, u, params, E.eval_list_items{{rest, v <> acc}}) == L.defined_as(list_onto(v <> acc, sr), E.eval_go(f, db, u, params, E.eval_list_items{{rest, v <> acc}})) : {EV}}}
) -> {{E.eval_go(1n+f, db, u, params, E.eval_list_item_after{{R.eval_ok{{v}}, rest, acc}}) == L.defined_as(list_onto(acc, F.v_cons(Some{{v}}, sr)), E.eval_go(1n+f, db, u, params, E.eval_list_item_after{{R.eval_ok{{v}}, rest, acc}})) : {EV}}}:
  match sr:
    case None{{}}:
      {{==}}
    case Some{{w}}:
      match w:
'''+''.join(f"        case {p}:\n          "+("hr" if 'cypher_list{' in p else "{==}")+"\n" for p,t in pats('x',False))+f'''
def list_step(
  {CTX}, +item: A.CypherExpr, +rest: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherValue>,
  +si: {MV}, +sr: {MV},
  +hi: {{go(1n+f, db, u, params, item) == L.defined_as(si, go(1n+f, db, u, params, item)) : {EV}}},
  +hr: {{E.eval_go(f, db, u, params, E.eval_list_items{{rest, list_acc(si, acc)}}) == L.defined_as(list_onto(list_acc(si, acc), sr), E.eval_go(f, db, u, params, E.eval_list_items{{rest, list_acc(si, acc)}})) : {EV}}}
) -> {{E.eval_go(2n+f, db, u, params, E.eval_list_items{{item <> rest, acc}}) == L.defined_as(list_onto(acc, F.v_cons(si, sr)), E.eval_go(2n+f, db, u, params, E.eval_list_items{{item <> rest, acc}})) : {EV}}}:
  match si:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
      %Equal.sym({EV}, go(1n+f, db, u, params, item), R.eval_ok{{v}}, hi) : {{E.eval_go(1n+f, db, u, params, E.eval_list_item_after{{_, rest, acc}}) == L.defined_as(list_onto(acc, F.v_cons(Some{{v}}, sr)), E.eval_go(1n+f, db, u, params, E.eval_list_item_after{{_, rest, acc}})) : {EV}}}
      list_step2(f, db, u, params, rest, acc, sr, v, hr)

def map_step3(
  c: Bool, +key: String, +v: A.CypherValue, +acc: List<&2, A.CypherMapEntry>, +ps: List<&2, A.CypherMapEntry>, +got: {EV},
  +hr: {{got == R.eval_ok{{A.cypher_map{{List.reverse.go(&2, A.CypherMapEntry, A.cypher_map_entry{{key, v}} <> acc, ps)}}}} : {EV}}}
) -> {{got == L.defined_as(map_onto(acc, Bool.pick({MV}, c, None{{}}, Some{{A.cypher_map{{A.cypher_map_entry{{key, v}} <> ps}}}})), got) : {EV}}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      hr

def map_step2(
  {CTX}, +key: String, +rest: List<&2, A.CypherMapEntryExpr>, +acc: List<&2, A.CypherMapEntry>,
  +sr: {MV}, +v: A.CypherValue,
  +hr: {{E.eval_go(f, db, u, params, E.eval_map_items{{rest, A.cypher_map_entry{{key, v}} <> acc}}) == L.defined_as(map_onto(A.cypher_map_entry{{key, v}} <> acc, sr), E.eval_go(f, db, u, params, E.eval_map_items{{rest, A.cypher_map_entry{{key, v}} <> acc}})) : {EV}}}
) -> {{E.eval_go(1n+f, db, u, params, E.eval_map_item_after{{R.eval_ok{{v}}, key, rest, acc}}) == L.defined_as(map_onto(acc, F.v_put(key, Some{{v}}, sr)), E.eval_go(1n+f, db, u, params, E.eval_map_item_after{{R.eval_ok{{v}}, key, rest, acc}})) : {EV}}}:
  match sr:
    case None{{}}:
      {{==}}
    case Some{{w}}:
      match w:
'''+''.join(f"        case {p}:\n          "+("map_step3(F.pairs_has(key, x0), key, v, acc, x0, E.eval_go(f, db, u, params, E.eval_map_items{rest, A.cypher_map_entry{key, v} <> acc}), hr)" if 'cypher_map{' in p else "{==}")+"\n" for p,t in pats('x',False))+f'''
def map_step(
  {CTX}, +key: String, +item: A.CypherExpr, +rest: List<&2, A.CypherMapEntryExpr>, +acc: List<&2, A.CypherMapEntry>,
  +si: {MV}, +sr: {MV},
  +hi: {{go(1n+f, db, u, params, item) == L.defined_as(si, go(1n+f, db, u, params, item)) : {EV}}},
  +hr: {{E.eval_go(f, db, u, params, E.eval_map_items{{rest, map_acc(si, key, acc)}}) == L.defined_as(map_onto(map_acc(si, key, acc), sr), E.eval_go(f, db, u, params, E.eval_map_items{{rest, map_acc(si, key, acc)}})) : {EV}}}
) -> {{E.eval_go(2n+f, db, u, params, E.eval_map_items{{A.cypher_map_entry_expr{{key, item}} <> rest, acc}}) == L.defined_as(map_onto(acc, F.v_put(key, si, sr)), E.eval_go(2n+f, db, u, params, E.eval_map_items{{A.cypher_map_entry_expr{{key, item}} <> rest, acc}})) : {EV}}}:
  match si:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
      %Equal.sym({EV}, go(1n+f, db, u, params, item), R.eval_ok{{v}}, hi) : {{E.eval_go(1n+f, db, u, params, E.eval_map_item_after{{_, key, rest, acc}}) == L.defined_as(map_onto(acc, F.v_put(key, Some{{v}}, sr)), E.eval_go(1n+f, db, u, params, E.eval_map_item_after{{_, key, rest, acc}})) : {EV}}}
      map_step2(f, db, u, params, key, rest, acc, sr, v, hr)

def fn_res(r: {EV}) -> {{r == L.defined_as(F.fn_result(r), r) : {EV}}}:
  match r:
    case R.eval_ok{{v}}:
      {{==}}
    case R.eval_error{{error}}:
      {{==}}

# the call itself, once the arguments' values are ws
def fn_call(c: Bool, +u: {ENV}, +name: String, +distinct: Bool, +ws: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> {{E.call_or_rand(c, u, name, distinct, ws, db) == L.defined_as(Bool.pick({MV}, c, None{{}}, F.fn_result(E.apply_function(name, distinct, ws, db))), E.call_or_rand(c, u, name, distinct, ws, db)) : {EV}}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      fn_res(E.apply_function(name, distinct, ws, db))

def fn_step2(
  {CTX}, +name: String, +distinct: Bool, +rest: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherValue>,
  +sr: {MV}, +v: A.CypherValue,
  +hr: {{E.eval_go(f, db, u, params, E.eval_args_items{{name, distinct, rest, v <> acc}}) == L.defined_as(F.fn_of(name, distinct, db, list_onto(v <> acc, sr)), E.eval_go(f, db, u, params, E.eval_args_items{{name, distinct, rest, v <> acc}})) : {EV}}}
) -> {{E.eval_go(1n+f, db, u, params, E.eval_args_item_after{{R.eval_ok{{v}}, name, distinct, rest, acc}}) == L.defined_as(F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(Some{{v}}, sr))), E.eval_go(1n+f, db, u, params, E.eval_args_item_after{{R.eval_ok{{v}}, name, distinct, rest, acc}})) : {EV}}}:
  match sr:
    case None{{}}:
      {{==}}
    case Some{{w}}:
      match w:
'''+''.join(f"        case {p}:\n          "+("hr" if 'cypher_list{' in p else "{==}")+"\n" for p,t in pats('x',False))+f'''
def fn_step(
  {CTX}, +name: String, +distinct: Bool, +item: A.CypherExpr, +rest: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherValue>,
  +si: {MV}, +sr: {MV},
  +hi: {{go(1n+f, db, u, params, item) == L.defined_as(si, go(1n+f, db, u, params, item)) : {EV}}},
  +hr: {{E.eval_go(f, db, u, params, E.eval_args_items{{name, distinct, rest, list_acc(si, acc)}}) == L.defined_as(F.fn_of(name, distinct, db, list_onto(list_acc(si, acc), sr)), E.eval_go(f, db, u, params, E.eval_args_items{{name, distinct, rest, list_acc(si, acc)}})) : {EV}}}
) -> {{E.eval_go(2n+f, db, u, params, E.eval_args_items{{name, distinct, item <> rest, acc}}) == L.defined_as(F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(si, sr))), E.eval_go(2n+f, db, u, params, E.eval_args_items{{name, distinct, item <> rest, acc}})) : {EV}}}:
  match si:
    case None{{}}:
      {{==}}
    case Some{{+v}}:
      %Equal.sym({EV}, go(1n+f, db, u, params, item), R.eval_ok{{v}}, hi) : {{E.eval_go(1n+f, db, u, params, E.eval_args_item_after{{_, name, distinct, rest, acc}}) == L.defined_as(F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(Some{{v}}, sr))), E.eval_go(1n+f, db, u, params, E.eval_args_item_after{{_, name, distinct, rest, acc}})) : {EV}}}
      fn_step2(f, db, u, params, name, distinct, rest, acc, sr, v, hr)

# what is proved of e: as an expression (items: False), or as the items of a
# list or map with acc already evaluated (items: True)
def Claim(+items: Bool, +e: A.CypherExpr, +accl: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +k: Nat) -> Type:
  match items:
    case False{{}}:
      Ok(Nat.add(L.need(e), k), db, u, params, e)
    case True{{}}:
      match e:
        case A.expr_list{{+xs}}:
          {{E.eval_go(pred(Nat.add(L.need(A.expr_list{{xs}}), k)), db, u, params, E.eval_list_items{{xs, accl}}) == L.defined_as(list_onto(accl, F.sem(A.expr_list{{xs}}, db, u)), E.eval_go(pred(Nat.add(L.need(A.expr_list{{xs}}), k)), db, u, params, E.eval_list_items{{xs, accl}})) : {EV}}}
        case A.expr_function{{+name, +xs, +distinct}}:
          {{E.eval_go(pred(Nat.add(L.need(A.expr_function{{name, xs, distinct}}), k)), db, u, params, E.eval_args_items{{name, distinct, xs, accl}}) == L.defined_as(F.fn_of(name, distinct, db, list_onto(accl, F.sem_go(A.expr_function{{name, xs, distinct}}, True{{}}, db, u))), E.eval_go(pred(Nat.add(L.need(A.expr_function{{name, xs, distinct}}), k)), db, u, params, E.eval_args_items{{name, distinct, xs, accl}})) : {EV}}}
        case A.expr_map{{+xs}}:
          {{E.eval_go(pred(Nat.add(L.need(A.expr_map{{xs}}), k)), db, u, params, E.eval_map_items{{xs, accm}}) == L.defined_as(map_onto(accm, F.sem(A.expr_map{{xs}}, db, u)), E.eval_go(pred(Nat.add(L.need(A.expr_map{{xs}}), k)), db, u, params, E.eval_map_items{{xs, accm}})) : {EV}}}
        case _:
          {{0n == 0n : Nat}}
''')
exprs=[('expr_literal',['value']),('expr_variable',['name']),('expr_parameter',['name']),('expr_property',['base','name']),('expr_label_test',['base','label']),('expr_index',['base','index']),('expr_slice',['base','start','stop','step']),('expr_unary',['op','arg']),('expr_binary',['op','left','right']),('expr_function',['name','args','distinct']),('expr_case',['input','branches','fallback']),('expr_list',['items']),('expr_map',['items']),('expr_list_comprehension',['variable','list','where_expr','projection']),('expr_pattern',['pattern']),('expr_count_star',[]),('expr_star',[]),('expr_all',[]),('expr_quantifier',['kind','variable','list','where_expr']),('expr_exists',['pattern']),('expr_exists_subquery',['tokens']),('expr_count_subquery',['tokens']),('expr_pattern_comprehension',['variable','pattern','where_expr','projection']),('expr_reduce',['accumulator','init','variable','list','expression'])]
binops=['or','xor','and','eq','neq','lt','le','gt','ge','in','starts_with','ends_with','contains','add','sub','mul','div','mod','pow','is_null','is_not_null']
REC=lambda e,k: f'sound_go({e}, False{{}}, Nil{{}}, Nil{{}}, db, u, params, {k})'
def mode(ind, false_leaf, true_leaf='{==}'):
    # false_leaf / true_leaf: text (may be multi-line, already unindented)
    def put(t, ind2): return ''.join(ind2+l+'\n' for l in t.rstrip('\n').split('\n'))
    return f"{ind}match items_mode:\n{ind}  case False{{}}:\n"+put(false_leaf, ind+'    ')+f"{ind}  case True{{}}:\n"+put(true_leaf, ind+'    ')
body={}
body['expr_variable']=mode('      ','var_ok(name, u)')
b='      match op:\n'
for op,leaf in [('not',f"not_ok(Nat.add(L.need(arg), k), db, u, params, arg, F.sem(arg, db, u), up1(arg, db, u, params, k, {REC('arg','1n+k')}))"),('plus','{==}'),('minus','{==}')]:
    b+=f'        case A.unary_{op}{{}}:\n'+mode('          ',leaf)
body['expr_unary']=b
body['expr_property']=mode('      ',f"property_ok(Nat.add(L.need(base), k), db, u, params, base, name, F.sem(base, db, u), up1(base, db, u, params, k, {REC('base','1n+k')}))")
b='      match op:\n'
HL=f"up_left(left, L.need(right), db, u, params, k, {REC('left','3n+Nat.add(L.need(right), k)')})"
HR=f"up_right(right, L.need(left), db, u, params, k, {REC('right','1n+Nat.add(L.need(left), k)')})"
for op in binops:
    b+=f'        case A.binary_{op}{{}}:\n'
    if op in('or','and') or op in [x[0] for x in VALUE_OPS]:
        leaf=f'{op}_ok(Nat.add(Nat.add(L.need(left), L.need(right)), k), db, u, params, left, right, F.sem(left, db, u), F.sem(right, db, u), {HL}, {HR})'
    elif op in('is_null','is_not_null'):
        leaf=f'{op}_ok(2n+Nat.add(Nat.add(L.need(left), L.need(right)), k), db, u, params, left, right, F.sem(left, db, u), {HL})'
    else:
        leaf='{==}'
    b+=mode('          ',leaf)
body['expr_binary']=b
def step(kind, acc, top):
    isl=kind=='list'
    ex='A.expr_list' if isl else 'A.expr_map'
    md='E.eval_list_items' if isl else 'E.eval_map_items'
    hd='item' if isl else 'A.cypher_map_entry_expr{key, item}'
    spec='F.v_cons(F.sem(item, db, u), F.sem(A.expr_list{rest}, db, u))' if isl else 'F.v_put(key, F.sem(item, db, u), F.sem(A.expr_map{rest}, db, u))'
    nacc=f'list_acc(F.sem(item, db, u), {acc})' if isl else f'map_acc(F.sem(item, db, u), key, {acc})'
    nL=f'L.need({ex}{{rest}})'
    f=f'pred(Nat.add({nL}, Nat.add(L.need(item), k)))'
    rec=f"sound_go({ex}{{rest}}, True{{}}, {nacc if isl else 'Nil{}'}, {'Nil{}' if isl else nacc}, db, u, params, Nat.add(L.need(item), k))"
    hi=f"{kind}_up_item(item, rest, db, u, params, k, {REC('item', f'Nat.add({nL}, k)')})"
    mdt=f'{md}{{{hd} <> rest, {acc}}}'
    sp = spec if top else f'{kind}_onto({acc}, {spec})'
    s=f"%{kind}_fuel(L.need(item), rest, k) : {{E.eval_go(_, db, u, params, {mdt}) == L.defined_as({sp}, E.eval_go(_, db, u, params, {mdt})) : {EV}}}\n"
    if top:
        s+=f"%{kind}_onto_nil({spec}) : {{E.eval_go(2n+{f}, db, u, params, {mdt}) == L.defined_as(_, E.eval_go(2n+{f}, db, u, params, {mdt})) : {EV}}}\n"
    key='' if isl else 'key, '
    s+=f"{kind}_step({f}, db, u, params, {key}item, rest, {acc}, F.sem(item, db, u), F.sem({ex}{{rest}}, db, u), {hi}, {rec})\n"
    return s
def fn_stepc(acc, top):
    spec='F.v_cons(F.sem(item, db, u), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u))'
    nL='L.need(A.expr_function{name, rest, distinct})'
    f=f'pred(Nat.add({nL}, Nat.add(L.need(item), k)))'
    rec=f"sound_go(A.expr_function{{name, rest, distinct}}, True{{}}, list_acc(F.sem(item, db, u), {acc}), Nil{{}}, db, u, params, Nat.add(L.need(item), k))"
    hi=f"fn_up_item(name, distinct, item, rest, db, u, params, k, {REC('item', f'Nat.add({nL}, k)')})"
    mdt=f'E.eval_args_items{{name, distinct, item <> rest, {acc}}}'
    sp=f'F.fn_of(name, distinct, db, {spec})' if top else f'F.fn_of(name, distinct, db, list_onto({acc}, {spec}))'
    s=f"%fn_fuel(name, distinct, L.need(item), rest, k) : {{E.eval_go(_, db, u, params, {mdt}) == L.defined_as({sp}, E.eval_go(_, db, u, params, {mdt})) : {EV}}}\n"
    if top:
        s+=f"%list_onto_nil({spec}) : {{E.eval_go(2n+{f}, db, u, params, {mdt}) == L.defined_as(F.fn_of(name, distinct, db, _), E.eval_go(2n+{f}, db, u, params, {mdt})) : {EV}}}\n"
    s+=f"fn_step({f}, db, u, params, name, distinct, item, rest, {acc}, F.sem(item, db, u), F.sem_go(A.expr_function{{name, rest, distinct}}, True{{}}, db, u), {hi}, {rec})\n"
    return s
def fn_nil(acc):
    ws='Nil{}' if acc=='Nil{}' else f'List.reverse(&2, A.CypherValue, {acc})'
    return f"fn_call(E.is_rand_call(name, {ws}), u, name, distinct, {ws}, db)"
body['expr_function']="      match args:\n        case Nil{}:\n"+mode('          ',fn_nil('Nil{}'),fn_nil('accl'))+"        case +item <> +rest:\n"+mode('          ',fn_stepc('Nil{}',True),fn_stepc('accl',False))
N=lambda x: f'L.need({x})'
AD=lambda *xs: xs[0] if len(xs)==1 else f'Nat.add({AD(*xs[:-1])}, {xs[-1]})' if False else None
def add(a,b): return f'Nat.add({a}, {b})'
def RC(e, c, K, f, lem):
    return f"recast({e}, db, u, params, {add(N(e), f'{c}n+{K}')}, {c}n+{f}, {lem}, {REC(e, f'{c}n+{K}')})"
nb,ni=N('base'),N('index')
fi=add(add(nb,ni),'k')
body['expr_index']=mode('      ',f"index_ok({fi}, db, u, params, base, index, F.sem(base, db, u), F.sem(index, db, u), {RC('base',2,add(ni,'k'),fi,f'ar2l({nb}, {ni}, k, 2n)')}, {RC('index',1,add(nb,'k'),fi,f'ar2r({nb}, {ni}, k, 1n)')})")
ns,nt=N('es'),N('et')
SB='sl_val(F.sem(base, db, u))'
def slice_leaf(S,T):
    if not S and not T:
        f=add(nb,'k')
        return f"slice_base(4n+{f}, db, u, params, base, None{{}}, None{{}}, F.sem(base, db, u), Some{{None{{}}}}, Some{{None{{}}}}, {RC('base',5,'k',f,f'add_swap({nb}, 5n, k)')}, slice_nn({f}, db, u, params, {SB}))"
    if S and not T:
        f=add(add(nb,ns),'k')
        return f"slice_base(6n+{f}, db, u, params, base, Some{{es}}, None{{}}, F.sem(base, db, u), F.int_of(F.sem(es, db, u)), Some{{None{{}}}}, {RC('base',7,add(ns,'k'),f,f'ar2l({nb}, {ns}, k, 7n)')}, slice_sn({f}, db, u, params, {SB}, es, F.sem(es, db, u), {RC('es',4,add(nb,'k'),f,f'ar2r({nb}, {ns}, k, 4n)')}))"
    if T and not S:
        f=add(add(nb,nt),'k')
        return f"slice_base(6n+{f}, db, u, params, base, None{{}}, Some{{et}}, F.sem(base, db, u), Some{{None{{}}}}, F.int_of(F.sem(et, db, u)), {RC('base',7,add(nt,'k'),f,f'ar2l({nb}, {nt}, k, 7n)')}, slice_ns({f}, db, u, params, {SB}, et, F.sem(et, db, u), {RC('et',3,add(nb,'k'),f,f'ar2r({nb}, {nt}, k, 3n)')}))"
    f=add(add(add(nb,ns),nt),'k')
    return f"slice_base(8n+{f}, db, u, params, base, Some{{es}}, Some{{et}}, F.sem(base, db, u), F.int_of(F.sem(es, db, u)), F.int_of(F.sem(et, db, u)), {RC('base',9,add(ns,add(nt,'k')),f,f'ar3a({nb}, {ns}, {nt}, k, 9n)')}, slice_ss({f}, db, u, params, {SB}, es, et, F.sem(es, db, u), F.sem(et, db, u), {RC('es',6,add(nb,add(nt,'k')),f,f'ar3b({nb}, {ns}, {nt}, k, 6n)')}, {RC('et',3,add(add(nb,ns),'k'),f,f'ar2r({add(nb,ns)}, {nt}, k, 3n)')}))"
b="      match start:\n"
for S in (False,True):
    b+="        case "+("Some{+es}" if S else "None{}")+":\n          match stop:\n"
    for T in (False,True):
        b+="            case "+("Some{+et}" if T else "None{}")+":\n              match step:\n                case None{}:\n"+mode('                  ',slice_leaf(S,T))+"                case Some{x}:\n"+mode('                  ','{==}')
body['expr_slice']=b
for kind,acc in (('list','accl'),('map','accm')):
    pat='+item <> +rest' if kind=='list' else 'A.cypher_map_entry_expr{+key, +item} <> +rest'
    body['expr_'+kind]="      match items:\n        case Nil{}:\n"+mode('          ','{==}')+f"        case {pat}:\n"+mode('          ',step(kind,'Nil{}',True),step(kind,acc,False))
plus={'expr_index':['base','index'],'expr_slice':['base'],'expr_function':['name','distinct'],'expr_variable':['name'],'expr_unary':['arg'],'expr_binary':['left','right'],'expr_property':['base','name']}
s=f'''# --- every expression -------------------------------------------------------------

def sound_go(e: A.CypherExpr, items_mode: Bool, +accl: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +k: Nat) -> Claim(items_mode, e, accl, accm, db, u, params, k):
  match e:
'''
for n,fs in exprs:
    ff=', '.join(('+' if x in plus.get(n,[]) else '')+x for x in fs)
    s+=f"    case A.{n}{{{ff}}}:\n"+body.get(n, mode('      ','{==}'))
o.append(s)
o.append('''def L.sound(e, db, u, params, k):
  sound_go(e, False{}, Nil{}, Nil{}, db, u, params, k)
''')
o.append(f'''def sound_default_go(+e: A.CypherExpr, +db: R.CypherDatabase, +u: {ENV}, +params: {ENV}, +k: Nat, +h: {{Nat.add(L.need(e), k) == 1073741824n : Nat}}) -> {{E.eval_default(e, db, u, params) == L.defined_as(F.sem(e, db, u), E.eval_default(e, db, u, params)) : {EV}}}:
  %h : {{E.eval(e, db, u, params, _) == L.defined_as(F.sem(e, db, u), E.eval(e, db, u, params, _)) : {EV}}}
  sound_go(e, False{{}}, Nil{{}}, Nil{{}}, db, u, params, k)

def L.sound_default(e, db, u, params, k):
  (n, h) = k
  sound_default_go(e, db, u, params, n, h)
''')
p=sys.argv[1]
c=open(p).read()
c=c[:c.index('# --- fuel ---')]
open(p,'w').write(c+'\n'.join(o))
