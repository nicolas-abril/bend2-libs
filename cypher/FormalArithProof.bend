# +, -, *, /, %, ^ and unary + and -: the evaluator's answers are
# FormalArith.bend's. (The case analyses between "gen" and "end" lines are
# tools/formal_gen.py's.)
import Base
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Integer.bend as I
import ./Temporal.bend as T
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Outcome.bend as O
import ./FormalArith.bend as FA

def fits_ok(n: Maybe<&2, W.W64>) -> O.Right(FA.fits(n), E.checked_wide(I.of_w64(n))):
  match n:
    case None{}:
      {==}
    case Some{x}:
      {==}

def by_ok(zero: Bool, n: Maybe<&2, W.W64>) -> O.Right(Bool.pick(O.Outcome, zero, O.fails{"ArithmeticError"}, FA.fits(n)), Bool.pick(R.CypherEval<A.CypherValue>, zero, R.eval_error{R.runtime_division_by_zero{}}, E.checked_wide(I.of_w64(n)))):
  match zero:
    case True{}:
      {==}
    case False{}:
      fits_ok(n)

# the calendar's answer, or where it has none, a TypeError
def calendar_ok(r: T.TResult, +op: A.CypherBinaryOp, +a: A.CypherValue, +b: A.CypherValue, h: {O.told(E.numeric_fallback(op, a, b)) == O.type_error() : O.Outcome}) -> O.Right(FA.calendar(r), E.temporal_or(r, op, a, b)):
  match r:
    case T.t_ok{v}:
      {==}
    case T.t_err{m}:
      {==}
    case T.t_none{}:
      h

# the cases where one operand is a duration and the other a number or a
# temporal value, per operator
def add_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FA.v_add(a, b), E.apply_binary(A.binary_add{}, a, b)):
  # gen: add_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_bool{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_bool{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          fits_ok(W.i64_add_checked(x0, y0))
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_integer{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_integer{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_float{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_float{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_string{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_string{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          Unit{}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_bytes{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_bytes{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_date{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_date{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_time{x0, x1}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_time{x0, x1}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_local_time{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_local_time{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_local_datetime{x0, x1}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_local_datetime{x0, x1}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_datetime{x0, x1, x2, x3}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_bool{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_bool{y0}, {==})
        case A.cypher_integer{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_integer{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_integer{y0}, {==})
        case A.cypher_float{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_float{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_float{y0}, {==})
        case A.cypher_string{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_string{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_string{y0}, {==})
        case A.cypher_bytes{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_bytes{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_bytes{y0}, {==})
        case A.cypher_date{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_date{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_date{y0}, {==})
        case A.cypher_time{+y0, +y1}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_time{y0, y1}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_time{y0, y1}, {==})
        case A.cypher_local_time{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_local_time{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_local_time{y0}, {==})
        case A.cypher_local_datetime{+y0, +y1}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_local_datetime{y0, y1}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_local_datetime{y0, y1}, {==})
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_datetime{y0, y1, y2, y3}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_datetime{y0, y1, y2, y3}, {==})
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_point{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_point{y0}, {==})
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_map{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_map{y0}, {==})
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_node{A.cypher_node_value{y0, y1, y2}}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_node{A.cypher_node_value{y0, y1, y2}}, {==})
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_relationship{A.cypher_relationship_value{y0, y1, y2, y3, y4}}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_relationship{A.cypher_relationship_value{y0, y1, y2, y3, y4}}, {==})
        case A.cypher_path{+y0}:
          calendar_ok(T.temporal_add(A.cypher_duration{x0}, A.cypher_path{y0}), A.binary_add{}, A.cypher_duration{x0}, A.cypher_path{y0}, {==})
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_point{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_point{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_map{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_map{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_node{A.cypher_node_value{x0, x1, x2}}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_node{A.cypher_node_value{x0, x1, x2}}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_add(A.cypher_path{x0}, A.cypher_duration{y0}), A.binary_add{}, A.cypher_path{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def sub_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FA.v_sub(a, b), E.apply_binary(A.binary_sub{}, a, b)):
  # gen: sub_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_bool{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_bool{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          fits_ok(W.i64_sub_checked(x0, y0))
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_integer{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_integer{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_float{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_float{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_string{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_string{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_bytes{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_bytes{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_date{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_date{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_time{x0, x1}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_time{x0, x1}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_local_time{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_local_time{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_local_datetime{x0, x1}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_local_datetime{x0, x1}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_datetime{x0, x1, x2, x3}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_point{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_point{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_list{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_list{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_map{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_map{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_node{A.cypher_node_value{x0, x1, x2}}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_node{A.cypher_node_value{x0, x1, x2}}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          calendar_ok(T.temporal_sub(A.cypher_path{x0}, A.cypher_duration{y0}), A.binary_sub{}, A.cypher_path{x0}, A.cypher_duration{y0}, {==})
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def mul_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FA.v_mul(a, b), E.apply_binary(A.binary_mul{}, a, b)):
  # gen: mul_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          fits_ok(W.i64_mul_checked(x0, y0))
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def div_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FA.v_div(a, b), E.apply_binary(A.binary_div{}, a, b)):
  # gen: div_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          by_ok(W.w_is_zero(y0), I.quotient(W.i64_divmod_checked(x0, y0)))
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def mod_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FA.v_mod(a, b), E.apply_binary(A.binary_mod{}, a, b)):
  # gen: mod_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          by_ok(W.w_is_zero(y0), I.remainder(W.i64_divmod_checked(x0, y0)))
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def pow_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FA.v_pow(a, b), E.apply_binary(A.binary_pow{}, a, b)):
  # gen: pow_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def plus_right(+a: A.CypherValue) -> O.Right(FA.v_plus(a), E.apply_unary(A.unary_plus{}, a)):
  # gen: plus_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def minus_right(+a: A.CypherValue) -> O.Right(FA.v_minus(a), E.apply_unary(A.unary_minus{}, a)):
  # gen: minus_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      fits_ok(W.i64_sub_checked(W.W64{0, 0}, x0))
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end
