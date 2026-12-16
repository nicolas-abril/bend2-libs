# The evaluator against the formal semantics of expressions (Formal.bend):
# wherever the semantics defines an expression's value, the evaluator returns
# that value, on any database, record and parameters, given fuel enough for
# the expression.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Formal.bend as F

# what the evaluator must answer: the value the semantics defines, and
# anything (got) where it defines none
def defined_as(spec: Maybe<&2, A.CypherValue>, got: R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match spec:
    case None{}:
      got
    case Some{v}:
      R.eval_ok{v}

# fuel that is enough to evaluate e: the evaluator spends one unit a step,
# and a fixed number of steps an operator
def need(e: A.CypherExpr) -> Nat:
  match e:
    case A.expr_unary{op, arg}:
      2n+need(arg)
    case A.expr_binary{op, left, right}:
      4n+Nat.add(need(left), need(right))
    case A.expr_property{base, name}:
      2n+need(base)
    case A.expr_index{base, index}:
      3n+Nat.add(need(base), need(index))
    case A.expr_slice{base, start, stop, step}:
      match start:
        case None{}:
          match stop:
            case None{}:
              6n+need(base)
            case Some{et}:
              8n+Nat.add(need(base), need(et))
        case Some{es}:
          match stop:
            case None{}:
              8n+Nat.add(need(base), need(es))
            case Some{et}:
              10n+Nat.add(Nat.add(need(base), need(es)), need(et))
    case A.expr_function{name, args, distinct}:
      match args:
        case Nil{}:
          3n
        case item <> rest:
          2n+Nat.add(need(item), need(A.expr_function{name, rest, distinct}))
    case A.expr_list{items}:
      match items:
        case Nil{}:
          2n
        case item <> rest:
          2n+Nat.add(need(item), need(A.expr_list{rest}))
    case A.expr_map{items}:
      match items:
        case Nil{}:
          2n
        case A.cypher_map_entry_expr{key, value} <> rest:
          2n+Nat.add(need(value), need(A.expr_map{rest}))
    case _:
      1n

law sound:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  for k: Nat
  {E.eval(e, db, u, params, Nat.add(need(e), k)) == defined_as(F.sem(e, db, u), E.eval(e, db, u, params, Nat.add(need(e), k))) : R.CypherEval<A.CypherValue>}

# the same with the evaluator's own fuel, for an expression that needs no
# more than it
law sound_default:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  for k: Nat where {Nat.add(need(e), k) == 1073741824n : Nat}
  {E.eval_default(e, db, u, params) == defined_as(F.sem(e, db, u), E.eval_default(e, db, u, params)) : R.CypherEval<A.CypherValue>}
