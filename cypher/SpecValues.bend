# An expression's value in a row depends on the values the row gives its
# variables, and on nothing else of it (frame). So what a pattern asks of the
# complete row (Spec.bend) may be tested in a row that has the variables it
# reads (PatternEval.check_ready).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./FormalIndex.bend as FI
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecCases.bend as C

def MV() -> Data:
  Maybe<&2, A.CypherValue>

# the rows give every variable of the expression, if there is one, the same value
def Reads(m: Maybe<&2, A.CypherExpr>, +u: S.Row(), +v: S.Row()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{e}:
      match e:
        case A.expr_variable{+a}:
          {F.record_get(a, u) == F.record_get(a, v) : MV()}
        case A.expr_property{base, _}:
          Reads(Some{base}, u, v)
        case A.expr_label_test{base, _}:
          Reads(Some{base}, u, v)
        case A.expr_index{base, index}:
          B.And<Reads(Some{base}, u, v), Reads(Some{index}, u, v)>
        case A.expr_slice{base, start, stop, step}:
          B.And<Reads(Some{base}, u, v), B.And<Reads(start, u, v), B.And<Reads(stop, u, v), Reads(step, u, v)>>>
        case A.expr_unary{_, arg}:
          Reads(Some{arg}, u, v)
        case A.expr_binary{_, left, right}:
          B.And<Reads(Some{left}, u, v), Reads(Some{right}, u, v)>
        case A.expr_function{name, arg <> rest, distinct}:
          B.And<Reads(Some{arg}, u, v), Reads(Some{A.expr_function{name, rest, distinct}}, u, v)>
        case A.expr_case{input, Nil{}, fallback}:
          B.And<Reads(input, u, v), Reads(fallback, u, v)>
        case A.expr_case{input, A.cypher_case_branch{value, when, then} <> rest, fallback}:
          B.And<Reads(value, u, v), B.And<Reads(Some{when}, u, v), B.And<Reads(Some{then}, u, v), Reads(Some{A.expr_case{input, rest, fallback}}, u, v)>>>
        case A.expr_list{item <> rest}:
          B.And<Reads(Some{item}, u, v), Reads(Some{A.expr_list{rest}}, u, v)>
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          B.And<Reads(Some{value}, u, v), Reads(Some{A.expr_map{rest}}, u, v)>
        case _:
          Unit

# the value of an expression, if there is one (only: the argument sem_go takes)
def value_of(m: Maybe<&2, A.CypherExpr>, only: Bool, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row()) -> MV():
  match m:
    case None{}:
      None{}
    case Some{e}:
      F.sem_go(e, only, db, u, Some{p})

def operand_is(logic: Bool, e: A.CypherExpr, +x: MV(), +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}) -> {F.operand_of(Some{p}, logic, e, x, db, u) == x : MV()}:
  match logic:
    case True{}:
      C.truth_is(e, x, db, u, p, h)
    case False{}:
      {==}

def two_of(-f: MV() -> MV() -> MV(), -a: MV(), -b: MV(), -c: MV(), -d: MV(), h: {a == b : MV()}, g: {c == d : MV()}) -> {f(a)(c) == f(b)(d) : MV()}:
  %h : {f(a)(c) == f(_)(d) : MV()}
  %g : {f(a)(c) == f(a)(_) : MV()}
  {==}

def three_of(-f: MV() -> MV() -> MV() -> MV(), -a: MV(), -b: MV(), -c: MV(), -d: MV(), -x: MV(), -y: MV(), h: {a == b : MV()}, g: {c == d : MV()}, k: {x == y : MV()}) -> {f(a)(c)(x) == f(b)(d)(y) : MV()}:
  %h : {f(a)(c)(x) == f(_)(d)(y) : MV()}
  %g : {f(a)(c)(x) == f(a)(_)(y) : MV()}
  %k : {f(a)(c)(x) == f(a)(c)(_) : MV()}
  {==}

def operand_same(+logic: Bool, +e: A.CypherExpr, +x: MV(), +y: MV(), +db: R.CypherDatabase, +u: S.Row(), +v: S.Row(), +p: S.Row(), +h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, q: {x == y : MV()}) -> {F.operand_of(Some{p}, logic, e, x, db, u) == F.operand_of(Some{p}, logic, e, y, db, v) : MV()}:
  %Equal.sym(MV(), F.operand_of(Some{p}, logic, e, x, db, u), x, operand_is(logic, e, x, db, u, p, h)) : {_ == F.operand_of(Some{p}, logic, e, y, db, v) : MV()}
  %Equal.sym(MV(), F.operand_of(Some{p}, logic, e, y, db, v), y, operand_is(logic, e, y, db, v, p, h)) : {x == _ : MV()}
  q

def truth_same(+e: A.CypherExpr, +x: MV(), +y: MV(), +db: R.CypherDatabase, +u: S.Row(), +v: S.Row(), +p: S.Row(), +h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, q: {x == y : MV()}) -> {F.truth_of(Some{p}, e, x, db, u) == F.truth_of(Some{p}, e, y, db, v) : MV()}:
  operand_same(True{}, e, x, y, db, u, v, p, h, q)

def slice_of(start: Maybe<&2, A.CypherExpr>, stop: Maybe<&2, A.CypherExpr>, step: Maybe<&2, A.CypherExpr>, a: MV(), b: MV(), c: MV()) -> MV():
  match start stop step:
    case None{} None{} None{}:
      F.sl(a, Some{None{}}, Some{None{}})
    case None{} Some{_} None{}:
      F.sl(a, Some{None{}}, F.int_of(c))
    case Some{_} None{} None{}:
      F.sl(a, F.int_of(b), Some{None{}})
    case Some{_} Some{_} None{}:
      F.sl(a, F.int_of(b), F.int_of(c))
    case _ _ Some{_}:
      None{}

# a slice from the values of its base and bounds
def slice_same(start: Maybe<&2, A.CypherExpr>, stop: Maybe<&2, A.CypherExpr>, step: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +v: S.Row(), -a: MV(), -b: MV(), h: {a == b : MV()}, g: {value_of(start, False{}, db, u, p) == value_of(start, False{}, db, v, p) : MV()}, k: {value_of(stop, False{}, db, u, p) == value_of(stop, False{}, db, v, p) : MV()}) -> {slice_of(start, stop, step, a, value_of(start, False{}, db, u, p), value_of(stop, False{}, db, u, p)) == slice_of(start, stop, step, b, value_of(start, False{}, db, v, p), value_of(stop, False{}, db, v, p)) : MV()}:
  three_of(x => y => z => slice_of(start, stop, step, x, y, z), a, b, value_of(start, False{}, db, u, p), value_of(start, False{}, db, v, p), value_of(stop, False{}, db, u, p), value_of(stop, False{}, db, v, p), h, g, k)

def slice_is(-base: A.CypherExpr, start: Maybe<&2, A.CypherExpr>, stop: Maybe<&2, A.CypherExpr>, step: Maybe<&2, A.CypherExpr>, -only: Bool, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row()) -> {F.sem_go(A.expr_slice{base, start, stop, step}, only, db, u, Some{p}) == slice_of(start, stop, step, F.sem_go(base, False{}, db, u, Some{p}), value_of(start, False{}, db, u, p), value_of(stop, False{}, db, u, p)) : MV()}:
  match start stop step:
    case None{} None{} None{}:
      {==}
    case None{} None{} Some{_}:
      {==}
    case None{} Some{_} None{}:
      {==}
    case None{} Some{_} Some{_}:
      {==}
    case Some{_} None{} None{}:
      {==}
    case Some{_} None{} Some{_}:
      {==}
    case Some{_} Some{_} None{}:
      {==}
    case Some{_} Some{_} Some{_}:
      {==}

# The value of an expression that holds no pattern is the same in two rows that
# give its variables the same values.
def frame(m: Maybe<&2, A.CypherExpr>, only: Bool, +db: R.CypherDatabase, +u: S.Row(), +v: S.Row(), +p: S.Row(), +h: {PE.maybe_has_pattern(m) == False{} : Bool}, +r: Reads(m, u, v)) -> {value_of(m, only, db, u, p) == value_of(m, only, db, v, p) : MV()}:
  match m only:
    case None{} _:
      {==}
    case Some{A.expr_literal{_}} _:
      {==}
    case Some{A.expr_parameter{_}} _:
      {==}
    case Some{A.expr_label_test{_, _}} _:
      {==}
    case Some{A.expr_list_comprehension{_, _, _, _}} _:
      {==}
    case Some{A.expr_pattern{_}} _:
      {==}
    case Some{A.expr_count_star{}} _:
      {==}
    case Some{A.expr_star{}} _:
      {==}
    case Some{A.expr_all{}} _:
      {==}
    case Some{A.expr_quantifier{_, _, _, _}} _:
      {==}
    case Some{A.expr_exists_subquery{_}} _:
      {==}
    case Some{A.expr_count_subquery{_}} _:
      {==}
    case Some{A.expr_pattern_comprehension{_, _, _, _}} _:
      {==}
    case Some{A.expr_reduce{_, _, _, _, _}} _:
      {==}
    case Some{A.expr_exists{+q}} +only:
      Empty.absurd({value_of(Some{A.expr_exists{q}}, only, db, u, p) == value_of(Some{A.expr_exists{q}}, only, db, v, p) : MV()}, B.no2(h))
    case Some{A.expr_variable{+a}} _:
      r
    case Some{A.expr_property{+base, +name}} _:
      Equal.cong(MV(), MV(), x => F.on1(x, w => F.v_key(w, name)), value_of(Some{base}, False{}, db, u, p), value_of(Some{base}, False{}, db, v, p), frame(Some{base}, False{}, db, u, v, p, h, r))
    case Some{A.expr_index{+base, +index}} _:
      two_of(a => b => F.on2(FI.v_index, a, b), value_of(Some{base}, False{}, db, u, p), value_of(Some{base}, False{}, db, v, p), value_of(Some{index}, False{}, db, u, p), value_of(Some{index}, False{}, db, v, p), frame(Some{base}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{base}), PE.maybe_has_pattern(Some{index}), h), B.fst(Reads(Some{base}, u, v), Reads(Some{index}, u, v), r)), frame(Some{index}, False{}, db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{base}), PE.maybe_has_pattern(Some{index}), h), B.snd(Reads(Some{base}, u, v), Reads(Some{index}, u, v), r)))
    case Some{A.expr_slice{+base, +start, +stop, +step}} +only:
      %Equal.sym(MV(), F.sem_go(A.expr_slice{base, start, stop, step}, only, db, u, Some{p}), slice_of(start, stop, step, F.sem_go(base, False{}, db, u, Some{p}), value_of(start, False{}, db, u, p), value_of(stop, False{}, db, u, p)), slice_is(base, start, stop, step, only, db, u, p)) : {_ == F.sem_go(A.expr_slice{base, start, stop, step}, only, db, v, Some{p}) : MV()}
      %Equal.sym(MV(), F.sem_go(A.expr_slice{base, start, stop, step}, only, db, v, Some{p}), slice_of(start, stop, step, F.sem_go(base, False{}, db, v, Some{p}), value_of(start, False{}, db, v, p), value_of(stop, False{}, db, v, p)), slice_is(base, start, stop, step, only, db, v, p)) : {slice_of(start, stop, step, F.sem_go(base, False{}, db, u, Some{p}), value_of(start, False{}, db, u, p), value_of(stop, False{}, db, u, p)) == _ : MV()}
      slice_same(start, stop, step, db, p, u, v, value_of(Some{base}, False{}, db, u, p), value_of(Some{base}, False{}, db, v, p),
        frame(Some{base}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{base}), Bool.or(PE.maybe_has_pattern(start), Bool.or(PE.maybe_has_pattern(stop), PE.maybe_has_pattern(step))), h), B.fst(Reads(Some{base}, u, v), B.And<Reads(start, u, v), B.And<Reads(stop, u, v), Reads(step, u, v)>>, r)),
        frame(start, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(start), Bool.or(PE.maybe_has_pattern(stop), PE.maybe_has_pattern(step)), B.or_fr(PE.maybe_has_pattern(Some{base}), Bool.or(PE.maybe_has_pattern(start), Bool.or(PE.maybe_has_pattern(stop), PE.maybe_has_pattern(step))), h)), B.fst(Reads(start, u, v), B.And<Reads(stop, u, v), Reads(step, u, v)>, B.snd(Reads(Some{base}, u, v), B.And<Reads(start, u, v), B.And<Reads(stop, u, v), Reads(step, u, v)>>, r))),
        frame(stop, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(stop), PE.maybe_has_pattern(step), B.or_fr(PE.maybe_has_pattern(start), Bool.or(PE.maybe_has_pattern(stop), PE.maybe_has_pattern(step)), B.or_fr(PE.maybe_has_pattern(Some{base}), Bool.or(PE.maybe_has_pattern(start), Bool.or(PE.maybe_has_pattern(stop), PE.maybe_has_pattern(step))), h))), B.fst(Reads(stop, u, v), Reads(step, u, v), B.snd(Reads(start, u, v), B.And<Reads(stop, u, v), Reads(step, u, v)>, B.snd(Reads(Some{base}, u, v), B.And<Reads(start, u, v), B.And<Reads(stop, u, v), Reads(step, u, v)>>, r)))))
    case Some{A.expr_unary{A.unary_not{}, +arg}} _:
      Equal.cong(MV(), MV(), x => F.on1(x, F.v_not), F.truth_of(Some{p}, arg, value_of(Some{arg}, False{}, db, u, p), db, u), F.truth_of(Some{p}, arg, value_of(Some{arg}, False{}, db, v, p), db, v), truth_same(arg, value_of(Some{arg}, False{}, db, u, p), value_of(Some{arg}, False{}, db, v, p), db, u, v, p, h, frame(Some{arg}, False{}, db, u, v, p, h, r)))
    case Some{A.expr_unary{A.unary_plus{}, _}} _:
      {==}
    case Some{A.expr_unary{A.unary_minus{}, _}} _:
      {==}
    case Some{A.expr_binary{+op, +left, +right}} _:
      two_of(a => b => F.binary_of(op, a, b), F.operand_of(Some{p}, F.is_logic(op), left, value_of(Some{left}, False{}, db, u, p), db, u), F.operand_of(Some{p}, F.is_logic(op), left, value_of(Some{left}, False{}, db, v, p), db, v), F.operand_of(Some{p}, F.is_logic(op), right, value_of(Some{right}, False{}, db, u, p), db, u), F.operand_of(Some{p}, F.is_logic(op), right, value_of(Some{right}, False{}, db, v, p), db, v), operand_same(F.is_logic(op), left, value_of(Some{left}, False{}, db, u, p), value_of(Some{left}, False{}, db, v, p), db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{left}), PE.maybe_has_pattern(Some{right}), h), frame(Some{left}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{left}), PE.maybe_has_pattern(Some{right}), h), B.fst(Reads(Some{left}, u, v), Reads(Some{right}, u, v), r))), operand_same(F.is_logic(op), right, value_of(Some{right}, False{}, db, u, p), value_of(Some{right}, False{}, db, v, p), db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{left}), PE.maybe_has_pattern(Some{right}), h), frame(Some{right}, False{}, db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{left}), PE.maybe_has_pattern(Some{right}), h), B.snd(Reads(Some{left}, u, v), Reads(Some{right}, u, v), r))))
    case Some{A.expr_function{_, Nil{}, _}} True{}:
      {==}
    case Some{A.expr_function{_, Nil{}, _}} False{}:
      {==}
    case Some{A.expr_function{+name, +item <> +rest, +distinct}} True{}:
      two_of(a => b => F.v_cons(a, b), value_of(Some{item}, False{}, db, u, p), value_of(Some{item}, False{}, db, v, p), value_of(Some{A.expr_function{name, rest, distinct}}, True{}, db, u, p), value_of(Some{A.expr_function{name, rest, distinct}}, True{}, db, v, p), frame(Some{item}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h), B.fst(Reads(Some{item}, u, v), Reads(Some{A.expr_function{name, rest, distinct}}, u, v), r)), frame(Some{A.expr_function{name, rest, distinct}}, True{}, db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h), B.snd(Reads(Some{item}, u, v), Reads(Some{A.expr_function{name, rest, distinct}}, u, v), r)))
    case Some{A.expr_function{+name, +item <> +rest, +distinct}} False{}:
      two_of(a => b => F.fn_of(name, distinct, db, F.v_cons(a, b)), value_of(Some{item}, False{}, db, u, p), value_of(Some{item}, False{}, db, v, p), value_of(Some{A.expr_function{name, rest, distinct}}, True{}, db, u, p), value_of(Some{A.expr_function{name, rest, distinct}}, True{}, db, v, p), frame(Some{item}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h), B.fst(Reads(Some{item}, u, v), Reads(Some{A.expr_function{name, rest, distinct}}, u, v), r)), frame(Some{A.expr_function{name, rest, distinct}}, True{}, db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h), B.snd(Reads(Some{item}, u, v), Reads(Some{A.expr_function{name, rest, distinct}}, u, v), r)))
    case Some{A.expr_list{Nil{}}} _:
      {==}
    case Some{A.expr_list{+item <> +rest}} _:
      two_of(a => b => F.v_cons(a, b), value_of(Some{item}, False{}, db, u, p), value_of(Some{item}, False{}, db, v, p), value_of(Some{A.expr_list{rest}}, False{}, db, u, p), value_of(Some{A.expr_list{rest}}, False{}, db, v, p), frame(Some{item}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_list{rest}}), h), B.fst(Reads(Some{item}, u, v), Reads(Some{A.expr_list{rest}}, u, v), r)), frame(Some{A.expr_list{rest}}, False{}, db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_list{rest}}), h), B.snd(Reads(Some{item}, u, v), Reads(Some{A.expr_list{rest}}, u, v), r)))
    case Some{A.expr_map{Nil{}}} _:
      {==}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +item} <> +rest}} _:
      two_of(a => b => F.v_put(key, a, b), value_of(Some{item}, False{}, db, u, p), value_of(Some{item}, False{}, db, v, p), value_of(Some{A.expr_map{rest}}, False{}, db, u, p), value_of(Some{A.expr_map{rest}}, False{}, db, v, p), frame(Some{item}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_map{rest}}), h), B.fst(Reads(Some{item}, u, v), Reads(Some{A.expr_map{rest}}, u, v), r)), frame(Some{A.expr_map{rest}}, False{}, db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{item}), PE.maybe_has_pattern(Some{A.expr_map{rest}}), h), B.snd(Reads(Some{item}, u, v), Reads(Some{A.expr_map{rest}}, u, v), r)))
    case Some{A.expr_case{Some{_}, _, _}} _:
      {==}
    case Some{A.expr_case{None{}, Nil{}, None{}}} _:
      {==}
    case Some{A.expr_case{None{}, Nil{}, Some{+other}}} _:
      frame(Some{other}, False{}, db, u, v, p, h, B.snd(Unit, Reads(Some{other}, u, v), r))
    case Some{A.expr_case{None{}, A.cypher_case_branch{Some{_}, _, _} <> _, _}} _:
      {==}
    case Some{A.expr_case{None{}, A.cypher_case_branch{None{}, +when, +then} <> +rest, +fallback}} _:
      three_of(a => b => c => F.case_of(a, b, c), F.truth_of(Some{p}, when, value_of(Some{when}, False{}, db, u, p), db, u), F.truth_of(Some{p}, when, value_of(Some{when}, False{}, db, v, p), db, v), value_of(Some{then}, False{}, db, u, p), value_of(Some{then}, False{}, db, v, p), value_of(Some{A.expr_case{None{}, rest, fallback}}, False{}, db, u, p), value_of(Some{A.expr_case{None{}, rest, fallback}}, False{}, db, v, p),
        truth_same(when, value_of(Some{when}, False{}, db, u, p), value_of(Some{when}, False{}, db, v, p), db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{when}), Bool.or(PE.maybe_has_pattern(Some{then}), PE.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h), frame(Some{when}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{when}), Bool.or(PE.maybe_has_pattern(Some{then}), PE.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h), B.fst(Reads(Some{when}, u, v), B.And<Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v)>, B.snd(Unit, B.And<Reads(Some{when}, u, v), B.And<Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v)>>, r)))),
        frame(Some{then}, False{}, db, u, v, p, B.or_fl(PE.maybe_has_pattern(Some{then}), PE.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}}), B.or_fr(PE.maybe_has_pattern(Some{when}), Bool.or(PE.maybe_has_pattern(Some{then}), PE.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h)), B.fst(Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v), B.snd(Reads(Some{when}, u, v), B.And<Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v)>, B.snd(Unit, B.And<Reads(Some{when}, u, v), B.And<Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v)>>, r)))),
        frame(Some{A.expr_case{None{}, rest, fallback}}, False{}, db, u, v, p, B.or_fr(PE.maybe_has_pattern(Some{then}), PE.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}}), B.or_fr(PE.maybe_has_pattern(Some{when}), Bool.or(PE.maybe_has_pattern(Some{then}), PE.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h)), B.snd(Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v), B.snd(Reads(Some{when}, u, v), B.And<Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v)>, B.snd(Unit, B.And<Reads(Some{when}, u, v), B.And<Reads(Some{then}, u, v), Reads(Some{A.expr_case{None{}, rest, fallback}}, u, v)>>, r)))))
