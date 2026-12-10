import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Integer.bend as I
import ./Temporal.bend as T
import ./Order.bend as O

# Pure, total openCypher expression evaluation.
#
# Public entry points:
#   eval(expr, db, env, params, fuel)
#   eval_default(expr, db, env, params)
#   eval_rows(expr, rows, db, params, fuel)
#   eval_aggregate(name, distinct, argument, rows, db, params, fuel)
#   aggregate_values(name, distinct, values)
#   all_values(values)
#
# Evaluation is a single fuel-first state machine. Every recursive transition
# decreases fuel, and all recursive calls go through eval_go; there is no mutual
# recursion, unsafe code, IO, clock access, mutation, or partial graph lookup.

# --- Public conventions ------------------------------------------------------

def count_star_name() -> String:
  "$count"

def predicate_results_name() -> String:
  "$predicates"

def default_fuel() -> Nat:
  1073741824n

type CypherSliceBound is Data:
  slice_bound_omitted{}
  slice_bound_null{}
  slice_bound_positive{value: U32}
  slice_bound_negative{magnitude: U32}

# --- Small total helpers -----------------------------------------------------

def maybe_fold(
  A: Data,
  B: Data,
  +value: Maybe<&2, A>,
  +none: B,
  some: A -> B
) -> B:
  match value:
    case None{}:
      none
    case Some{item}:
      some(item)

def checked_u32_add(+left: U32, +right: U32) -> Maybe<&2, U32>:
  +result = U32.add(left, right)
  Bool.pick(Maybe<&2, U32>, U32.is_lt(result, left), None{}, Some{result})

def checked_u32_mul(+left: U32, +right: U32) -> Maybe<&2, U32>:
  +result = U32.mul(left, right)
  Bool.pick(Maybe<&2, U32>, Bool.and(U32.is_ne(left, 0), U32.is_ne(U32.div(result, left), right)), None{}, Some{result})

def checked_u32_div(+left: U32, +right: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, U32.is_eq(right, 0), None{}, Some{U32.div(left, right)})

def type_error(+expected: String, +value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_type_error{expected, R.value_type(value)}}

def arity_error(
  +name: String,
  +expected: U32,
  +actual: U32
) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_function_arity{name, expected, actual}}

def checked_wide(result: Maybe<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, result, R.eval_error{R.runtime_integer_overflow{}}, value => R.eval_ok{value})

def checked_wide_division(right: A.CypherValue, result: Maybe<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    I.is_zero(right),
    R.eval_error{R.runtime_division_by_zero{}},
    checked_wide(result)
  )

def is_null(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_null{}:
      True{}
    case _:
      False{}

def eval_fold(
  A: Data,
  B: Data,
  +result: R.CypherEval<A>,
  failure: R.CypherRuntimeError -> B,
  success: A -> B
) -> B:
  match result:
    case R.eval_error{error}:
      failure(error)
    case R.eval_ok{value}:
      success(value)

def ord_fold(
  A: Type,
  +order: R.CypherOrder,
  less: Unit -> A,
  equal: Unit -> A,
  greater: Unit -> A
) -> A:
  Bool.pick(A, R.runtime_order_is_lt(order), less(Unit{}), Bool.pick(A, R.runtime_order_is_eq(order), equal(Unit{}), greater(Unit{})))

def slice_bound_parts(value: I.CypherIntegerParts) -> R.CypherEval<CypherSliceBound>:
  match value:
    case I.cypher_integer_parts{+negative, high, +low}:
      Bool.pick(
        R.CypherEval<CypherSliceBound>,
        U32.is_eq(high, 0),
        Bool.pick(
          R.CypherEval<CypherSliceBound>,
          negative,
          R.eval_ok{slice_bound_negative{low}},
          R.eval_ok{slice_bound_positive{low}}
        ),
        Bool.pick(
          R.CypherEval<CypherSliceBound>,
          negative,
          R.eval_ok{slice_bound_negative{4294967295}},
          R.eval_ok{slice_bound_positive{4294967295}}
        )
      )

def slice_bound(+value: A.CypherValue) -> R.CypherEval<CypherSliceBound>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{slice_bound_null{}}
    case A.cypher_integer{number}:
      R.eval_ok{slice_bound_positive{number}}
    case A.cypher_negative_integer{magnitude}:
      R.eval_ok{slice_bound_negative{magnitude}}
    case A.cypher_wide_integer{_, _, _}:
      maybe_fold(
        I.CypherIntegerParts,
        R.CypherEval<CypherSliceBound>,
        I.to_parts(value),
        R.eval_error{R.runtime_type_error{"integer or null", R.value_type(value)}},
        slice_bound_parts
      )
    case _:
      R.eval_error{R.runtime_type_error{"integer or null", R.value_type(value)}}

# --- Unary and scalar operators ---------------------------------------------

def apply_not_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_bool{flag}:
      R.eval_ok{A.cypher_bool{Bool.not(flag)}}
    case _:
      R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def apply_plus_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_integer{_}:
      R.eval_ok{value}
    case A.cypher_negative_integer{_}:
      R.eval_ok{value}
    case A.cypher_wide_integer{_, _, _}:
      R.eval_ok{value}
    case A.cypher_float{_}:
      R.eval_ok{value}
    case _:
      type_error("number", value)

def apply_minus_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_integer{0}:
      R.eval_ok{A.cypher_integer{0}}
    case A.cypher_integer{value}:
      R.eval_ok{A.cypher_negative_integer{value}}
    case A.cypher_negative_integer{magnitude}:
      R.eval_ok{A.cypher_integer{magnitude}}
    case A.cypher_wide_integer{_, _, _}:
      checked_wide(I.integer_negate(value))
    case A.cypher_float{number}:
      R.eval_ok{A.cypher_float{FL.sub(FL.F64{0, 0}, number)}}
    case _:
      type_error("number", value)

def apply_unary(
  +op: A.CypherUnaryOp,
  +value: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.unary_not{}:
      apply_not_value(value)
    case A.unary_plus{}:
      apply_plus_value(value)
    case A.unary_minus{}:
      apply_minus_value(value)

def logic_not(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_bool{flag}:
      R.eval_ok{A.cypher_bool{Bool.not(flag)}}
    case _:
      R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def logic_combine(
  +and_op: Bool,
  +xor_op: Bool,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_null{} A.cypher_bool{right_flag}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        xor_op,
        R.eval_ok{A.cypher_null{}},
        Bool.pick(
          R.CypherEval<A.CypherValue>,
          and_op,
          Bool.pick(R.CypherEval<A.CypherValue>, right_flag, R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_bool{False{}}}),
          Bool.pick(R.CypherEval<A.CypherValue>, right_flag, R.eval_ok{A.cypher_bool{True{}}}, R.eval_ok{A.cypher_null{}})
        )
      )
    case A.cypher_bool{left_flag} A.cypher_null{}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        xor_op,
        R.eval_ok{A.cypher_null{}},
        Bool.pick(
          R.CypherEval<A.CypherValue>,
          and_op,
          Bool.pick(R.CypherEval<A.CypherValue>, left_flag, R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_bool{False{}}}),
          Bool.pick(R.CypherEval<A.CypherValue>, left_flag, R.eval_ok{A.cypher_bool{True{}}}, R.eval_ok{A.cypher_null{}})
        )
      )
    case A.cypher_bool{left_flag} A.cypher_bool{right_flag}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        xor_op,
        R.eval_ok{A.cypher_bool{Bool.xor(left_flag, right_flag)}},
        Bool.pick(
          R.CypherEval<A.CypherValue>,
          and_op,
          R.eval_ok{A.cypher_bool{Bool.and(left_flag, right_flag)}},
          R.eval_ok{A.cypher_bool{Bool.or(left_flag, right_flag)}}
        )
      )
    case _ _:
      R.eval_error{R.runtime_non_boolean{R.value_type(left)}}

def apply_logic(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_and{}:
      logic_combine(True{}, False{}, left, right)
    case A.binary_or{}:
      logic_combine(False{}, False{}, left, right)
    case A.binary_xor{}:
      logic_combine(False{}, True{}, left, right)
    case _:
      R.eval_error{R.runtime_non_boolean{"invalid boolean operator"}}

# --- Three-valued equality --------------------------------------------------
# Lists and maps compare element by element: a definite difference (a
# different length, key set or element) is false, otherwise any null inside
# makes the answer null ([null] = [1] is null, [1, null] = [2, null] false).

type CypherEqPair is Data:
  cypher_eq_pair{left: A.CypherValue, right: A.CypherValue}

def eq_zip(xs: List<&2, A.CypherValue>, +ys: List<&2, A.CypherValue>, +acc: List<&2, CypherEqPair>) -> Maybe<&2, List<&2, CypherEqPair>>:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          Some{acc}
        case _ <> _:
          None{}
    case x <> xr:
      match ys:
        case Nil{}:
          None{}
        case y <> yr:
          eq_zip(xr, yr, cypher_eq_pair{x, y} <> acc)

def eq_map_pairs.found(
  found: Maybe<&2, A.CypherValue>,
  value: A.CypherValue,
  acc: Maybe<&2, List<&2, CypherEqPair>>
) -> Maybe<&2, List<&2, CypherEqPair>>:
  match found:
    case None{}:
      None{}
    case Some{other}:
      match acc:
        case None{}:
          None{}
        case Some{pairs}:
          Some{cypher_eq_pair{value, other} <> pairs}

def eq_map_pairs(
  left: List<&2, A.CypherMapEntry>,
  +right: List<&2, A.CypherMapEntry>,
  acc: Maybe<&2, List<&2, CypherEqPair>>
) -> Maybe<&2, List<&2, CypherEqPair>>:
  match left:
    case Nil{}:
      acc
    case A.cypher_map_entry{+key, value} <> rest:
      eq_map_pairs(rest, right, eq_map_pairs.found(R.map_get(key, right), value, acc))

def eq_maps(
  +left: List<&2, A.CypherMapEntry>,
  +right: List<&2, A.CypherMapEntry>
) -> Maybe<&2, List<&2, CypherEqPair>>:
  Bool.pick(
    Maybe<&2, List<&2, CypherEqPair>>,
    U32.is_eq(R.runtime_list_length(A.CypherMapEntry, left), R.runtime_list_length(A.CypherMapEntry, right)),
    eq_map_pairs(left, right, Some{Nil{}}),
    None{}
  )

def is_float_value(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_float{_}:
      True{}
    case _:
      False{}

def number_as_float(+value: A.CypherValue) -> Maybe<&2, FL.F64>:
  match value:
    case A.cypher_integer{number}:
      Some{FL.from_u32(number)}
    case A.cypher_negative_integer{magnitude}:
      Some{FL.sub(FL.F64{0, 0}, FL.from_u32(magnitude))}
    case A.cypher_wide_integer{_, _, _}:
      Some{I.integer_to_float(value)}
    case A.cypher_float{number}:
      Some{number}
    case _:
      None{}

def scalar_eq.float(left: Maybe<&2, FL.F64>, right: Maybe<&2, FL.F64>) -> Bool:
  match left right:
    case Some{x} Some{y}:
      FL.eq(x, y)
    case _ _:
      False{}

# numbers compare by value across integers and floats (1 = 1.0; NaN equals nothing)
def scalar_eq(+left: A.CypherValue, +right: A.CypherValue) -> Bool:
  Bool.pick(
    Bool,
    Bool.or(is_float_value(left), is_float_value(right)),
    scalar_eq.float(number_as_float(left), number_as_float(right)),
    R.value_eq(left, right)
  )

def eq_join(
  more: Maybe<&2, List<&2, CypherEqPair>>,
  rest: List<&2, CypherEqPair>
) -> Maybe<&2, List<&2, CypherEqPair>>:
  match more:
    case None{}:
      None{}
    case Some{pairs}:
      Some{List.append(&2, CypherEqPair, pairs, rest)}

# The pairs still to compare (None: a list or map pair differed in shape, so
# the answer is false). Result: None for unknown (null), Some{b} for b.
def ternary_eq_go(+fuel: Nat, pending: Maybe<&2, List<&2, CypherEqPair>>, +saw_null: Bool) -> Maybe<&2, Bool>:
  match fuel:
    case 0n:
      None{}
    case 1n+next_fuel:
      match pending:
        case None{}:
          Some{False{}}
        case Some{pairs}:
          match pairs:
            case Nil{}:
              Bool.pick(Maybe<&2, Bool>, saw_null, None{}, Some{True{}})
            case cypher_eq_pair{+left, +right} <> +rest:
              match left right:
                case A.cypher_null{} _:
                  ternary_eq_go(next_fuel, Some{rest}, True{})
                case _ A.cypher_null{}:
                  ternary_eq_go(next_fuel, Some{rest}, True{})
                case A.cypher_list{xs} A.cypher_list{ys}:
                  ternary_eq_go(next_fuel, eq_zip(xs, ys, rest), saw_null)
                case A.cypher_map{xs} A.cypher_map{ys}:
                  ternary_eq_go(next_fuel, eq_join(eq_maps(xs, ys), rest), saw_null)
                case _ _:
                  Bool.pick(Maybe<&2, Bool>, scalar_eq(left, right), ternary_eq_go(next_fuel, Some{rest}, saw_null), Some{False{}})

def ternary_eq(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, Bool>:
  ternary_eq_go(1073741824n, Some{[cypher_eq_pair{left, right}]}, False{})

def ternary_value(+negate: Bool, result: Maybe<&2, Bool>) -> A.CypherValue:
  match result:
    case None{}:
      A.cypher_null{}
    case Some{+b}:
      A.cypher_bool{Bool.pick(Bool, negate, Bool.not(b), b)}

def ternary_is_true(result: Maybe<&2, Bool>) -> Bool:
  match result:
    case Some{b}:
      b
    case None{}:
      False{}

def ternary_is_unknown(result: Maybe<&2, Bool>) -> Bool:
  match result:
    case Some{_}:
      False{}
    case None{}:
      True{}

# x IN list: true if some element equals x, else null if some comparison was
# unknown, else false (null IN [] is false)
def membership_go(+needle: A.CypherValue, items: List<&2, A.CypherValue>, +saw_null: Bool) -> A.CypherValue:
  match items:
    case Nil{}:
      Bool.pick(A.CypherValue, saw_null, A.cypher_null{}, A.cypher_bool{False{}})
    case item <> rest:
      +result = ternary_eq(needle, item)
      Bool.pick(
        A.CypherValue,
        ternary_is_true(result),
        A.cypher_bool{True{}},
        membership_go(needle, rest, Bool.or(saw_null, ternary_is_unknown(result)))
      )

def apply_equality(
  +negate: Bool,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      R.eval_ok{ternary_value(negate, ternary_eq(left, right))}

def comparison_order(
  +op: A.CypherBinaryOp,
  +order: R.CypherOrder
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_lt{}:
      Bool.pick(R.CypherEval<A.CypherValue>, R.runtime_order_is_lt(order), R.eval_ok{A.cypher_bool{True{}}}, R.eval_ok{A.cypher_bool{False{}}})
    case A.binary_le{}:
      Bool.pick(R.CypherEval<A.CypherValue>, R.runtime_order_is_gt(order), R.eval_ok{A.cypher_bool{False{}}}, R.eval_ok{A.cypher_bool{True{}}})
    case A.binary_gt{}:
      Bool.pick(R.CypherEval<A.CypherValue>, R.runtime_order_is_gt(order), R.eval_ok{A.cypher_bool{True{}}}, R.eval_ok{A.cypher_bool{False{}}})
    case A.binary_ge{}:
      Bool.pick(R.CypherEval<A.CypherValue>, R.runtime_order_is_lt(order), R.eval_ok{A.cypher_bool{False{}}}, R.eval_ok{A.cypher_bool{True{}}})
    case _:
      R.eval_error{R.runtime_type_error{"comparison operator", "operator"}}

# --- Ordering comparison (<, <=, >, >=) ---------------------------------------
# Lists compare element by element, then by length; the first pair that is
# not equal decides. A null in that position (or values of different kinds)
# makes the result null, and NaN makes every ordering false.

type CypherCmp3 is Data:
  cmp3_order{order: R.CypherOrder}
  cmp3_null{}
  cmp3_false{}

type CypherCmpTask is Data:
  cmp_pair{left: A.CypherValue, right: A.CypherValue}
  cmp_lengths{order: R.CypherOrder}

def value_is_nan(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_float{x}:
      FL.is_nan(x)
    case _:
      False{}

def cmp_zip(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>, +tail: List<&2, CypherCmpTask>) -> List<&2, CypherCmpTask>:
  match xs:
    case Nil{}:
      tail
    case x <> xr:
      match ys:
        case Nil{}:
          tail
        case y <> yr:
          cmp_pair{x, y} <> cmp_zip(xr, yr, tail)

def cmp3_is_eq(+c: CypherCmp3) -> Bool:
  match c:
    case cmp3_order{R.order_eq{}}:
      True{}
    case _:
      False{}

# values of different kinds do not compare (null); NaN against a number makes
# every ordering false (NaN > 'a' is null, NaN > 1 is false)
def cmp_scalar.order(order: Maybe<&2, R.CypherOrder>, nan: Bool) -> CypherCmp3:
  match order:
    case None{}:
      cmp3_null{}
    case Some{o}:
      Bool.pick(CypherCmp3, nan, cmp3_false{}, cmp3_order{o})

def cmp_scalar(+left: A.CypherValue, +right: A.CypherValue) -> CypherCmp3:
  cmp_scalar.order(R.compare_values(left, right), Bool.or(value_is_nan(left), value_is_nan(right)))

def compare3_go(+fuel: Nat, tasks: List<&2, CypherCmpTask>) -> CypherCmp3:
  match fuel:
    case 0n:
      cmp3_null{}
    case 1n+next_fuel:
      match tasks:
        case Nil{}:
          cmp3_order{R.order_eq{}}
        case cmp_lengths{+order} <> rest:
          Bool.pick(CypherCmp3, R.runtime_order_is_eq(order), compare3_go(next_fuel, rest), cmp3_order{order})
        case cmp_pair{+left, +right} <> rest:
          match left right:
            case A.cypher_null{} _:
              cmp3_null{}
            case _ A.cypher_null{}:
              cmp3_null{}
            case A.cypher_list{xs} A.cypher_list{ys}:
              compare3_go(next_fuel, cmp_zip(xs, ys, cmp_lengths{R.runtime_u32_compare(R.runtime_list_length(A.CypherValue, xs), R.runtime_list_length(A.CypherValue, ys))} <> rest))
            case _ _:
              +c = cmp_scalar(left, right)
              Bool.pick(CypherCmp3, cmp3_is_eq(c), compare3_go(next_fuel, rest), c)

def compare3(left: A.CypherValue, right: A.CypherValue) -> CypherCmp3:
  compare3_go(1073741824n, [cmp_pair{left, right}])

def apply_comparison3(+op: A.CypherBinaryOp, c: CypherCmp3) -> R.CypherEval<A.CypherValue>:
  match c:
    case cmp3_null{}:
      R.eval_ok{A.cypher_null{}}
    case cmp3_false{}:
      R.eval_ok{A.cypher_bool{False{}}}
    case cmp3_order{order}:
      comparison_order(op, order)

def apply_comparison(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      apply_comparison3(op, compare3(left, right))

def integer_pow_go(
  +fuel: Nat,
  +exponent: U32,
  +base: U32,
  +acc: Maybe<&2, U32>
) -> Maybe<&2, U32>:
  match fuel:
    case 0n:
      None{}
    case 1n+next_fuel:
      match exponent:
        case 0:
          acc
        case _:
          match acc:
            case None{}:
              None{}
            case Some{value}:
              Bool.pick(
                Maybe<&2, U32>,
                U32.is_eq(U32.mod(exponent, 2), 0),
                maybe_fold(U32, Maybe<&2, U32>, checked_u32_mul(base, base), None{}, squared => integer_pow_go(next_fuel, U32.div(exponent, 2), squared, Some{value})),
                maybe_fold(U32, Maybe<&2, U32>, checked_u32_mul(value, base), None{}, multiplied => integer_pow_go(next_fuel, R.runtime_u32_pred(exponent), base, Some{multiplied}))
              )

def integer_pow(+base: U32, +exponent: U32) -> Maybe<&2, U32>:
  integer_pow_go(65n, exponent, base, Some{1})

def apply_float_arithmetic(
  +op: A.CypherBinaryOp,
  +left: FL.F64,
  +right: FL.F64
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_add{}:
      R.eval_ok{A.cypher_float{FL.add(left, right)}}
    case A.binary_sub{}:
      R.eval_ok{A.cypher_float{FL.sub(left, right)}}
    case A.binary_mul{}:
      R.eval_ok{A.cypher_float{FL.mul(left, right)}}
    case A.binary_div{}:
      R.eval_ok{A.cypher_float{FL.div(left, right)}}
    case A.binary_mod{}:
      R.eval_ok{A.cypher_float{FL.sub(left, FL.mul(FL.div(left, right), right))}}
    case A.binary_pow{}:
      R.eval_ok{A.cypher_float{FL.pow(left, right)}}
    case _:
      R.eval_error{R.runtime_type_error{"arithmetic operator", "operator"}}

def make_integer(+negative: Bool, +magnitude: U32) -> A.CypherValue:
  Bool.pick(
    A.CypherValue,
    Bool.and(negative, Bool.not(U32.is_eq(magnitude, 0))),
    A.cypher_negative_integer{magnitude},
    A.cypher_integer{magnitude}
  )

def negate_integer_value(+value: A.CypherValue) -> A.CypherValue:
  match value:
    case A.cypher_integer{number}:
      make_integer(True{}, number)
    case A.cypher_negative_integer{magnitude}:
      make_integer(False{}, magnitude)
    case _:
      value

def add_integer_values(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_wide_integer{_, _, _} _:
      checked_wide(I.integer_add(left, right))
    case _ A.cypher_wide_integer{_, _, _}:
      checked_wide(I.integer_add(left, right))
    case A.cypher_integer{a} A.cypher_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_add(a, b),
        checked_wide(I.integer_add(left, right)),
        number => R.eval_ok{A.cypher_integer{number}}
      )
    case A.cypher_negative_integer{a} A.cypher_negative_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_add(a, b),
        checked_wide(I.integer_add(left, right)),
        number => R.eval_ok{A.cypher_negative_integer{number}}
      )
    case A.cypher_integer{+a} A.cypher_negative_integer{+b}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_ge(a, b),
        R.eval_ok{make_integer(False{}, U32.sub(a, b))},
        R.eval_ok{make_integer(True{}, U32.sub(b, a))}
      )
    case A.cypher_negative_integer{+a} A.cypher_integer{+b}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_ge(a, b),
        R.eval_ok{make_integer(True{}, U32.sub(a, b))},
        R.eval_ok{make_integer(False{}, U32.sub(b, a))}
      )
    case _ _:
      type_error("integer", left)

def sub_integer_values(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_wide_integer{_, _, _} _:
      checked_wide(I.integer_sub(left, right))
    case _ A.cypher_wide_integer{_, _, _}:
      checked_wide(I.integer_sub(left, right))
    case _ _:
      add_integer_values(left, negate_integer_value(right))

def mul_integer_values(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_wide_integer{_, _, _} _:
      checked_wide(I.integer_mul(left, right))
    case _ A.cypher_wide_integer{_, _, _}:
      checked_wide(I.integer_mul(left, right))
    case A.cypher_integer{a} A.cypher_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_mul(a, b),
        checked_wide(I.integer_mul(left, right)),
        number => R.eval_ok{A.cypher_integer{number}}
      )
    case A.cypher_negative_integer{a} A.cypher_negative_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_mul(a, b),
        checked_wide(I.integer_mul(left, right)),
        number => R.eval_ok{A.cypher_integer{number}}
      )
    case A.cypher_integer{a} A.cypher_negative_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_mul(a, b),
        checked_wide(I.integer_mul(left, right)),
        number => R.eval_ok{make_integer(True{}, number)}
      )
    case A.cypher_negative_integer{a} A.cypher_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_mul(a, b),
        checked_wide(I.integer_mul(left, right)),
        number => R.eval_ok{make_integer(True{}, number)}
      )
    case _ _:
      type_error("integer", left)

def div_integer_values(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_wide_integer{_, _, _} _:
      checked_wide_division(right, I.integer_div(left, right))
    case _ A.cypher_wide_integer{_, _, _}:
      checked_wide_division(right, I.integer_div(left, right))
    case A.cypher_integer{a} A.cypher_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_div(a, b),
        R.eval_error{R.runtime_division_by_zero{}},
        number => R.eval_ok{A.cypher_integer{number}}
      )
    case A.cypher_negative_integer{a} A.cypher_negative_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_div(a, b),
        R.eval_error{R.runtime_division_by_zero{}},
        number => R.eval_ok{A.cypher_integer{number}}
      )
    case A.cypher_integer{a} A.cypher_negative_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_div(a, b),
        R.eval_error{R.runtime_division_by_zero{}},
        number => R.eval_ok{make_integer(True{}, number)}
      )
    case A.cypher_negative_integer{a} A.cypher_integer{b}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        checked_u32_div(a, b),
        R.eval_error{R.runtime_division_by_zero{}},
        number => R.eval_ok{make_integer(True{}, number)}
      )
    case _ _:
      type_error("integer", left)

def mod_integer_values(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_wide_integer{_, _, _} _:
      checked_wide_division(right, I.integer_mod(left, right))
    case _ A.cypher_wide_integer{_, _, _}:
      checked_wide_division(right, I.integer_mod(left, right))
    case A.cypher_integer{+a} A.cypher_integer{+b}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_eq(b, 0),
        R.eval_error{R.runtime_division_by_zero{}},
        R.eval_ok{A.cypher_integer{U32.mod(a, b)}}
      )
    case A.cypher_negative_integer{+a} A.cypher_integer{+b}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_eq(b, 0),
        R.eval_error{R.runtime_division_by_zero{}},
        R.eval_ok{make_integer(True{}, U32.mod(a, b))}
      )
    case A.cypher_integer{+a} A.cypher_negative_integer{+b}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_eq(b, 0),
        R.eval_error{R.runtime_division_by_zero{}},
        R.eval_ok{make_integer(True{}, U32.mod(a, b))}
      )
    case A.cypher_negative_integer{+a} A.cypher_negative_integer{+b}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_eq(b, 0),
        R.eval_error{R.runtime_division_by_zero{}},
        R.eval_ok{A.cypher_integer{U32.mod(a, b)}}
      )
    case _ _:
      type_error("integer", left)

def pow_integer_values(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_wide_integer{_, _, _} A.cypher_integer{exponent}:
      checked_wide(I.integer_pow(left, exponent))
    case A.cypher_integer{base} A.cypher_integer{+exponent}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        integer_pow(base, exponent),
        checked_wide(I.integer_pow(left, exponent)),
        number => R.eval_ok{A.cypher_integer{number}}
      )
    case A.cypher_negative_integer{base} A.cypher_integer{+exponent}:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        integer_pow(base, exponent),
        checked_wide(I.integer_pow(left, exponent)),
        number => R.eval_ok{make_integer(Bool.not(U32.is_eq(U32.mod(exponent, 2), 0)), number)}
      )
    case _ _:
      type_error("non-negative integer exponent", right)

def apply_integer_arithmetic(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_add{}:
      add_integer_values(left, right)
    case A.binary_sub{}:
      sub_integer_values(left, right)
    case A.binary_mul{}:
      mul_integer_values(left, right)
    case A.binary_div{}:
      div_integer_values(left, right)
    case A.binary_mod{}:
      mod_integer_values(left, right)
    case A.binary_pow{}:
      pow_integer_values(left, right)
    case _:
      type_error("arithmetic operator", left)

def numeric_fallback(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    Bool.or(is_float_value(left), is_float_value(right)),
    maybe_fold(
      FL.F64,
      R.CypherEval<A.CypherValue>,
      number_as_float(left),
      type_error("number", left),
      left_number => maybe_fold(
        FL.F64,
        R.CypherEval<A.CypherValue>,
        number_as_float(right),
        type_error("number", right),
        right_number => apply_float_arithmetic(op, left_number, right_number)
      )
    ),
    apply_integer_arithmetic(op, left, right)
  )

def temporal_add_result(opt: Maybe<&2, String>, wrap: String -> A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match opt:
    case None{}: R.eval_error{R.runtime_argument_error{"temporal arithmetic", "invalid temporal operation"}}
    case Some{text}: R.eval_ok{wrap(text)}

def add_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_date{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_date_text(lt, rt, False{}), text => A.cypher_date{text})
    case A.cypher_duration{lt} A.cypher_date{rt}:
      temporal_add_result(T.add_duration_to_date_text(rt, lt, False{}), text => A.cypher_date{text})
    case A.cypher_local_time{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_local_time_text(lt, rt, False{}), text => A.cypher_local_time{text})
    case A.cypher_duration{lt} A.cypher_local_time{rt}:
      temporal_add_result(T.add_duration_to_local_time_text(rt, lt, False{}), text => A.cypher_local_time{text})
    case A.cypher_time{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_time_text(lt, rt, False{}), text => A.cypher_time{text})
    case A.cypher_duration{lt} A.cypher_time{rt}:
      temporal_add_result(T.add_duration_to_time_text(rt, lt, False{}), text => A.cypher_time{text})
    case A.cypher_local_datetime{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_localdatetime_text(lt, rt, False{}), text => A.cypher_local_datetime{text})
    case A.cypher_duration{lt} A.cypher_local_datetime{rt}:
      temporal_add_result(T.add_duration_to_localdatetime_text(rt, lt, False{}), text => A.cypher_local_datetime{text})
    case A.cypher_datetime{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_datetime_text(lt, rt, False{}), text => A.cypher_datetime{text})
    case A.cypher_duration{lt} A.cypher_datetime{rt}:
      temporal_add_result(T.add_duration_to_datetime_text(rt, lt, False{}), text => A.cypher_datetime{text})
    case A.cypher_duration{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_durations_text(lt, rt, False{}), text => A.cypher_duration{text})
    case _ _:
      numeric_fallback(A.binary_add{}, left, right)

def add_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{left_text} A.cypher_string{right_text}:
      R.eval_ok{A.cypher_string{String.append(left_text, right_text)}}
    case A.cypher_list{left_items} A.cypher_list{right_items}:
      R.eval_ok{A.cypher_list{List.append(&2, A.CypherValue, left_items, right_items)}}
    case A.cypher_bytes{left_items} A.cypher_bytes{right_items}:
      R.eval_ok{A.cypher_bytes{List.append(&2, U32, left_items, right_items)}}
    # a list and an element: appended, or prepended
    case A.cypher_list{left_items} _:
      R.eval_ok{A.cypher_list{List.append(&2, A.CypherValue, left_items, [right])}}
    case _ A.cypher_list{right_items}:
      R.eval_ok{A.cypher_list{left <> right_items}}
    case _ _:
      add_temporal_values(left, right)

def sub_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_date{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_date_text(lt, rt, True{}), text => A.cypher_date{text})
    case A.cypher_local_time{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_local_time_text(lt, rt, True{}), text => A.cypher_local_time{text})
    case A.cypher_time{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_time_text(lt, rt, True{}), text => A.cypher_time{text})
    case A.cypher_local_datetime{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_localdatetime_text(lt, rt, True{}), text => A.cypher_local_datetime{text})
    case A.cypher_datetime{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_duration_to_datetime_text(lt, rt, True{}), text => A.cypher_datetime{text})
    case A.cypher_duration{lt} A.cypher_duration{rt}:
      temporal_add_result(T.add_durations_text(lt, rt, True{}), text => A.cypher_duration{text})
    case _ _:
      numeric_fallback(A.binary_sub{}, left, right)

def sub_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      sub_temporal_values(left, right)

def mul_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_duration{lt} _:
      temporal_add_result(T.duration_mul_text(lt, right), text => A.cypher_duration{text})
    case _ A.cypher_duration{rt}:
      temporal_add_result(T.duration_mul_text(rt, left), text => A.cypher_duration{text})
    case _ _:
      numeric_fallback(A.binary_mul{}, left, right)

def mul_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      mul_temporal_values(left, right)

def div_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_duration{lt} _:
      temporal_add_result(T.duration_div_text(lt, right), text => A.cypher_duration{text})
    case _ _:
      numeric_fallback(A.binary_div{}, left, right)

def div_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      div_temporal_values(left, right)

def mod_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      numeric_fallback(A.binary_mod{}, left, right)

def pow_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    # ^ always gives a float (2 ^ 3 is 8.0)
    case _ _:
      maybe_fold(
        FL.F64,
        R.CypherEval<A.CypherValue>,
        number_as_float(left),
        type_error("number", left),
        left_number => maybe_fold(
          FL.F64,
          R.CypherEval<A.CypherValue>,
          number_as_float(right),
          type_error("number", right),
          right_number => R.eval_ok{A.cypher_float{FL.pow(left_number, right_number)}}
        )
      )

def apply_arithmetic(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_add{}:
      add_values(left, right)
    case A.binary_sub{}:
      sub_values(left, right)
    case A.binary_mul{}:
      mul_values(left, right)
    case A.binary_div{}:
      div_values(left, right)
    case A.binary_mod{}:
      mod_values(left, right)
    case A.binary_pow{}:
      pow_values(left, right)
    case _:
      type_error("arithmetic operator", left)

def starts_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{text} A.cypher_string{part}:
      R.eval_ok{A.cypher_bool{String.starts_with(text, part)}}
    # not strings: null (as for any operand of the wrong type)
    case _ _:
      R.eval_ok{A.cypher_null{}}

def ends_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{text} A.cypher_string{part}:
      R.eval_ok{A.cypher_bool{String.ends_with(text, part)}}
    # not strings: null (as for any operand of the wrong type)
    case _ _:
      R.eval_ok{A.cypher_null{}}

def contains_any(
  +items: List<&2, A.CypherValue>,
  +needles: List<&2, A.CypherValue>
) -> Bool:
  match needles:
    case Nil{}:
      False{}
    case needle <> rest:
      Bool.pick(Bool, R.runtime_list_member(A.CypherValue, R.value_eq, needle, items), True{}, contains_any(items, rest))

def contains_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{text} A.cypher_string{part}:
      R.eval_ok{A.cypher_bool{String.contains(text, part)}}
    # not strings (lists included): null
    case _ _:
      R.eval_ok{A.cypher_null{}}

def apply_string_predicate(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_starts_with{}:
      starts_values(left, right)
    case A.binary_ends_with{}:
      ends_values(left, right)
    case A.binary_contains{}:
      contains_values(left, right)
    case _:
      R.eval_error{R.runtime_type_error{"string predicate", "operator"}}

def apply_membership(
  +right: A.CypherValue,
  +left: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match right:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_list{items}:
      R.eval_ok{membership_go(left, items, False{})}
    case A.cypher_map{entries}:
      match left:
        case A.cypher_null{}:
          R.eval_ok{A.cypher_null{}}
        case A.cypher_string{key}:
          maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.map_get(key, entries), R.eval_ok{A.cypher_bool{False{}}}, _ => R.eval_ok{A.cypher_bool{True{}}})
        case _:
          type_error("string key", left)
    case _:
      type_error("list or map", right)

def apply_binary(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_or{}:
      apply_logic(op, left, right)
    case A.binary_xor{}:
      apply_logic(op, left, right)
    case A.binary_and{}:
      apply_logic(op, left, right)
    case A.binary_eq{}:
      apply_equality(False{}, left, right)
    case A.binary_neq{}:
      apply_equality(True{}, left, right)
    case A.binary_lt{}:
      apply_comparison(op, left, right)
    case A.binary_le{}:
      apply_comparison(op, left, right)
    case A.binary_gt{}:
      apply_comparison(op, left, right)
    case A.binary_ge{}:
      apply_comparison(op, left, right)
    case A.binary_in{}:
      apply_membership(right, left)
    case A.binary_starts_with{}:
      apply_string_predicate(op, left, right)
    case A.binary_ends_with{}:
      apply_string_predicate(op, left, right)
    case A.binary_contains{}:
      apply_string_predicate(op, left, right)
    case A.binary_add{}:
      apply_arithmetic(op, left, right)
    case A.binary_sub{}:
      apply_arithmetic(op, left, right)
    case A.binary_mul{}:
      apply_arithmetic(op, left, right)
    case A.binary_div{}:
      apply_arithmetic(op, left, right)
    case A.binary_mod{}:
      apply_arithmetic(op, left, right)
    case A.binary_pow{}:
      apply_arithmetic(op, left, right)
    case A.binary_is_null{}:
      R.eval_ok{A.cypher_bool{is_null(left)}}
    case A.binary_is_not_null{}:
      R.eval_ok{A.cypher_bool{Bool.not(is_null(left))}}

# --- Access, CASE, and predicates --------------------------------------------

def index_result(+base: A.CypherValue, +index: U32) -> R.CypherEval<A.CypherValue>:
  maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.index_get(base, index), R.eval_ok{A.cypher_null{}}, value => R.eval_ok{value})

def apply_index_integer(
  +base: A.CypherValue,
  +index: U32
) -> R.CypherEval<A.CypherValue>:
  match base:
    case A.cypher_list{_}:
      index_result(base, index)
    case A.cypher_bytes{_}:
      index_result(base, index)
    case _:
      type_error("list, string, or bytes", base)

def apply_negative_index(
  +base: A.CypherValue,
  +magnitude: U32
) -> R.CypherEval<A.CypherValue>:
  maybe_fold(
    U32,
    R.CypherEval<A.CypherValue>,
    R.size_value(base),
    type_error("list, string, or bytes", base),
    +length => Bool.pick(
      R.CypherEval<A.CypherValue>,
      U32.is_gt(magnitude, length),
      R.eval_ok{A.cypher_null{}},
      apply_index_integer(base, U32.sub(length, magnitude))
    )
  )

def apply_index_parts(
  +base: A.CypherValue,
  +index: A.CypherValue,
  value: I.CypherIntegerParts
) -> R.CypherEval<A.CypherValue>:
  match value:
    case I.cypher_integer_parts{+negative, high, +low}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_eq(high, 0),
        Bool.pick(
          R.CypherEval<A.CypherValue>,
          negative,
          apply_negative_index(base, low),
          apply_index_integer(base, low)
        ),
        R.eval_ok{A.cypher_null{}}
      )

def apply_index(
  +index: A.CypherValue,
  +base: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match index:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{key}:
      match base:
        case A.cypher_list{_}:
          type_error("integer or null", index)
        case A.cypher_string{_}:
          type_error("integer or null", index)
        case A.cypher_bytes{_}:
          type_error("integer or null", index)
        case _:
          maybe_fold(
            A.CypherValue,
            R.CypherEval<A.CypherValue>,
            R.property_get(base, key),
            R.eval_ok{A.cypher_null{}},
            value => R.eval_ok{value}
          )
    case A.cypher_integer{number}:
      apply_index_integer(base, number)
    case A.cypher_negative_integer{magnitude}:
      apply_negative_index(base, magnitude)
    case A.cypher_wide_integer{_, _, _}:
      maybe_fold(
        I.CypherIntegerParts,
        R.CypherEval<A.CypherValue>,
        I.to_parts(index),
        type_error("integer or null", index),
        value => apply_index_parts(base, index, value)
      )
    case _:
      type_error("integer or null", index)

def apply_slice(
  +base: A.CypherValue,
  +start: Maybe<&2, U32>,
  +stop: Maybe<&2, U32>,
  +step: U32
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    U32.is_eq(step, 0),
    R.eval_error{R.runtime_invalid_slice{"step must not be zero"}},
    maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.slice_value(base, start, stop, step), type_error("list, string, or bytes", base), value => R.eval_ok{value})
  )

def case_simple(
  +value: A.CypherValue,
  +when: A.CypherValue
) -> R.CypherEval<Bool>:
  match value when:
    case A.cypher_null{} _:
      R.eval_ok{False{}}
    case _ A.cypher_null{}:
      R.eval_ok{False{}}
    case _ _:
      R.eval_ok{R.value_eq(value, when)}

def case_matches(
  +input: Maybe<&2, A.CypherValue>,
  +when: A.CypherValue
) -> R.CypherEval<Bool>:
  match input:
    case None{}:
      match when:
        case A.cypher_null{}:
          R.eval_ok{False{}}
        case A.cypher_bool{flag}:
          R.eval_ok{flag}
        case _:
          R.eval_error{R.runtime_non_boolean{R.value_type(when)}}
    case Some{value}:
      case_simple(value, when)

def all_values_go(
  +values: List<&2, A.CypherValue>,
  +seen_null: Bool
) -> R.CypherEval<A.CypherValue>:
  match values:
    case Nil{}:
      match seen_null:
        case True{}:
          R.eval_ok{A.cypher_null{}}
        case False{}:
          R.eval_ok{A.cypher_bool{True{}}}
    case value <> rest:
      match value:
        case A.cypher_bool{False{}}:
          R.eval_ok{A.cypher_bool{False{}}}
        case A.cypher_bool{True{}}:
          all_values_go(rest, seen_null)
        case A.cypher_null{}:
          all_values_go(rest, True{})
        case _:
          R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def all_values(values: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  all_values_go(values, False{})

def any_values_go(
  +values: List<&2, A.CypherValue>,
  +seen_null: Bool
) -> R.CypherEval<A.CypherValue>:
  match values:
    case Nil{}:
      Bool.pick(R.CypherEval<A.CypherValue>, seen_null, R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_bool{False{}}})
    case value <> rest:
      match value:
        case A.cypher_bool{True{}}:
          R.eval_ok{A.cypher_bool{True{}}}
        case A.cypher_bool{False{}}:
          any_values_go(rest, seen_null)
        case A.cypher_null{}:
          any_values_go(rest, True{})
        case _:
          R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def any_values(values: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  any_values_go(values, False{})

def true_count_values_go(
  +values: List<&2, A.CypherValue>,
  +count: U32
) -> R.CypherEval<U32>:
  match values:
    case Nil{}:
      R.eval_ok{count}
    case A.cypher_bool{True{}} <> rest:
      true_count_values_go(rest, U32.add(count, 1))
    case A.cypher_bool{False{}} <> rest:
      true_count_values_go(rest, count)
    case A.cypher_null{} <> rest:
      true_count_values_go(rest, count)
    case value <> _:
      R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def values_have_null(values: List<&2, A.CypherValue>) -> Bool:
  match values:
    case Nil{}:
      False{}
    case A.cypher_null{} <> _:
      True{}
    case _ <> rest:
      values_have_null(rest)

# Three-valued: a null predicate result may be true or false, so it decides
# the answer only when the known results do not.
def none_values(+values: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  eval_fold(
    U32,
    R.CypherEval<A.CypherValue>,
    true_count_values_go(values, 0),
    error => R.eval_error{error},
    count => Bool.pick(
      R.CypherEval<A.CypherValue>,
      U32.is_ne(count, 0),
      R.eval_ok{A.cypher_bool{False{}}},
      Bool.pick(R.CypherEval<A.CypherValue>, values_have_null(values), R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_bool{True{}}})
    )
  )

def single_values(+values: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  eval_fold(
    U32,
    R.CypherEval<A.CypherValue>,
    true_count_values_go(values, 0),
    error => R.eval_error{error},
    +count => Bool.pick(
      R.CypherEval<A.CypherValue>,
      U32.is_gt(count, 1),
      R.eval_ok{A.cypher_bool{False{}}},
      Bool.pick(R.CypherEval<A.CypherValue>, values_have_null(values), R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_bool{U32.is_eq(count, 1)}})
    )
  )

# --- DISTINCT and aggregates -------------------------------------------------

def distinct_values(
  +values: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match values:
    case Nil{}:
      Nil{}
    case value <> rest:
      Bool.pick(List<&2, A.CypherValue>, R.runtime_list_member(A.CypherValue, R.value_eq, value, rest), distinct_values(rest), value <> distinct_values(rest))

type CypherFunctionKind is Data:
  function_unknown{name: String}
  function_count{}
  function_sum{}
  function_avg{}
  function_min{}
  function_max{}
  function_collect{}
  function_size{}
  function_head{}
  function_last{}
  function_tail{}
  function_keys{}
  function_labels{}
  function_type{}
  function_id{}
  function_properties{}
  function_start_node{}
  function_end_node{}
  function_nodes{}
  function_relationships{}
  function_length{}
  function_to_integer{}
  function_to_float{}
  function_to_string{}
  function_coalesce{}
  function_all{}
  function_none{}
  function_single{}
  function_abs{}
  function_sign{}
  function_to_boolean{}
  function_reverse{}
  function_range{}
  function_rand{}
  function_sqrt{}
  function_ceiling{}
  function_floor{}
  function_round{}
  function_split{}
  function_substring{}
  function_to_lower{}
  function_date{}
  function_time{}
  function_datetime{}
  function_timestamp{}
  function_local_datetime{}
  function_local_time{}
  function_duration{}

def function_kind_extra(+name: String) -> CypherFunctionKind:
  match name:
    case "none":
      function_none{}
    case "single":
      function_single{}
    case "abs":
      function_abs{}
    case "sign":
      function_sign{}
    case "toboolean":
      function_to_boolean{}
    case "reverse":
      function_reverse{}
    case "range":
      function_range{}
    case "rand":
      function_rand{}
    case "sqrt":
      function_sqrt{}
    case "ceil":
      function_ceiling{}
    case "floor":
      function_floor{}
    case "round":
      function_round{}
    case "split":
      function_split{}
    case "substring":
      function_substring{}
    case "tolower":
      function_to_lower{}
    case "localtime":
      function_local_time{}
    case "duration":
      function_duration{}
    case _:
      function_unknown{name}

def function_kind(+name: String) -> CypherFunctionKind:
  Bool.pick(
    CypherFunctionKind,
    String.eq(name, "count"),
    function_count{},
    Bool.pick(
      CypherFunctionKind,
      String.eq(name, "sum"),
      function_sum{},
      Bool.pick(
        CypherFunctionKind,
        String.eq(name, "avg"),
        function_avg{},
        Bool.pick(
          CypherFunctionKind,
          String.eq(name, "min"),
          function_min{},
          Bool.pick(
            CypherFunctionKind,
            String.eq(name, "max"),
            function_max{},
            Bool.pick(
              CypherFunctionKind,
              String.eq(name, "collect"),
              function_collect{},
              Bool.pick(
                CypherFunctionKind,
                String.eq(name, "size"),
                function_size{},
                Bool.pick(
                  CypherFunctionKind,
                  String.eq(name, "head"),
                  function_head{},
                  Bool.pick(
                    CypherFunctionKind,
                    String.eq(name, "last"),
                    function_last{},
                    Bool.pick(
                      CypherFunctionKind,
                      String.eq(name, "tail"),
                      function_tail{},
                      Bool.pick(
                        CypherFunctionKind,
                        String.eq(name, "keys"),
                        function_keys{},
                        Bool.pick(
                          CypherFunctionKind,
                          String.eq(name, "labels"),
                          function_labels{},
                          Bool.pick(
                            CypherFunctionKind,
                            String.eq(name, "type"),
                            function_type{},
                            Bool.pick(
                              CypherFunctionKind,
                              String.eq(name, "id"),
                              function_id{},
                              Bool.pick(
                                CypherFunctionKind,
                                String.eq(name, "properties"),
                                function_properties{},
                                Bool.pick(
                                  CypherFunctionKind,
                                  String.eq(name, "startnode"),
                                  function_start_node{},
                                  Bool.pick(
                                    CypherFunctionKind,
                                    String.eq(name, "endnode"),
                                    function_end_node{},
                                    Bool.pick(
                                      CypherFunctionKind,
                                      String.eq(name, "nodes"),
                                      function_nodes{},
                                      Bool.pick(
                                        CypherFunctionKind,
                                        String.eq(name, "relationships"),
                                        function_relationships{},
                                        Bool.pick(
                                          CypherFunctionKind,
                                          String.eq(name, "length"),
                                          function_length{},
                                          Bool.pick(
                                            CypherFunctionKind,
                                            String.eq(name, "tointeger"),
                                            function_to_integer{},
                                            Bool.pick(
                                              CypherFunctionKind,
                                              String.eq(name, "tofloat"),
                                              function_to_float{},
                                              Bool.pick(
                                                CypherFunctionKind,
                                                String.eq(name, "tostring"),
                                                function_to_string{},
                                                Bool.pick(
                                                  CypherFunctionKind,
                                                  String.eq(name, "coalesce"),
                                                  function_coalesce{},
                                                  Bool.pick(
                                                    CypherFunctionKind,
                                                    String.eq(name, "all"),
                                                    function_all{},
                                                    Bool.pick(
                                                      CypherFunctionKind,
                                                      String.eq(name, "date"),
                                                      function_date{},
                                                      Bool.pick(
                                                        CypherFunctionKind,
                                                        String.eq(name, "time"),
                                                        function_time{},
                                                        Bool.pick(
                                                          CypherFunctionKind,
                                                          String.eq(name, "datetime"),
                                                          function_datetime{},
                                                          Bool.pick(
                                                            CypherFunctionKind,
                                                            String.eq(name, "timestamp"),
                                                            function_timestamp{},
                                                            Bool.pick(
                                                              CypherFunctionKind,
                                                              String.eq(name, "localdatetime"),
                                                              function_local_datetime{},
                                                              function_kind_extra(name)
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
  )

def is_percentile_aggregate(+name: String) -> Bool:
  Bool.or(String.eq(name, "percentilecont"), String.eq(name, "percentiledisc"))

def is_aggregate(+name: String) -> Bool:
  Bool.pick(
    Bool,
    String.eq(name, "count"),
    True{},
    Bool.pick(
      Bool,
      String.eq(name, "sum"),
      True{},
      Bool.pick(
        Bool,
        String.eq(name, "avg"),
        True{},
        Bool.pick(
          Bool,
          String.eq(name, "min"),
          True{},
          Bool.pick(
            Bool,
            String.eq(name, "max"),
            True{},
            Bool.pick(
              Bool,
              String.eq(name, "collect"),
              True{},
              is_percentile_aggregate(name)
            )
          )
        )
      )
    )
  )

def sum_values_go(
  +values: List<&2, A.CypherValue>,
  +integer_acc: A.CypherValue,
  +float_acc: FL.F64,
  +saw_float: Bool,
  +saw_value: Bool
) -> R.CypherEval<A.CypherValue>:
  match values:
    case Nil{}:
      match saw_float:
        case True{}:
          R.eval_ok{A.cypher_float{float_acc}}
        case False{}:
          match saw_value:
            case True{}:
              R.eval_ok{integer_acc}
            case False{}:
              R.eval_ok{A.cypher_integer{0}}
    case A.cypher_null{} <> rest:
      sum_values_go(rest, integer_acc, float_acc, saw_float, saw_value)
    case A.cypher_integer{number} <> rest:
      eval_fold(
        A.CypherValue,
        R.CypherEval<A.CypherValue>,
        add_values(integer_acc, A.cypher_integer{number}),
        error => R.eval_error{error},
        next_acc => sum_values_go(rest, next_acc, FL.add(float_acc, FL.from_u32(number)), saw_float, True{})
      )
    case A.cypher_negative_integer{magnitude} <> rest:
      eval_fold(
        A.CypherValue,
        R.CypherEval<A.CypherValue>,
        add_values(integer_acc, A.cypher_negative_integer{magnitude}),
        error => R.eval_error{error},
        next_acc => sum_values_go(rest, next_acc, FL.add(float_acc, FL.sub(FL.F64{0, 0}, FL.from_u32(magnitude))), saw_float, True{})
      )
    case A.cypher_wide_integer{negative, high, low} <> rest:
      +number : A.CypherValue = A.cypher_wide_integer{negative, high, low}
      eval_fold(
        A.CypherValue,
        R.CypherEval<A.CypherValue>,
        add_values(integer_acc, number),
        error => R.eval_error{error},
        next_acc => sum_values_go(rest, next_acc, FL.add(float_acc, I.integer_to_float(number)), saw_float, True{})
      )
    case A.cypher_float{number} <> rest:
      sum_values_go(rest, integer_acc, FL.add(float_acc, number), True{}, True{})
    case value <> _:
      R.eval_error{R.runtime_invalid_aggregate{"sum"}}

def average_values_go(
  +values: List<&2, A.CypherValue>,
  +acc: FL.F64,
  +count: U32
) -> R.CypherEval<A.CypherValue>:
  match values:
    case Nil{}:
      Bool.pick(R.CypherEval<A.CypherValue>, U32.is_eq(count, 0), R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_float{FL.div(acc, FL.from_u32(count))}})
    case A.cypher_null{} <> rest:
      average_values_go(rest, acc, count)
    case A.cypher_integer{number} <> rest:
      average_values_go(rest, FL.add(acc, FL.from_u32(number)), U32.add(count, 1))
    case A.cypher_negative_integer{magnitude} <> rest:
      average_values_go(rest, FL.add(acc, FL.sub(FL.F64{0, 0}, FL.from_u32(magnitude))), U32.add(count, 1))
    case A.cypher_wide_integer{negative, high, low} <> rest:
      +number : A.CypherValue = A.cypher_wide_integer{negative, high, low}
      average_values_go(rest, FL.add(acc, I.integer_to_float(number)), U32.add(count, 1))
    case A.cypher_float{number} <> rest:
      average_values_go(rest, FL.add(acc, number), U32.add(count, 1))
    case _ <> _:
      R.eval_error{R.runtime_invalid_aggregate{"avg"}}

def cmp_is_lt(c: Cmp) -> Bool:
  match c:
    case LT{}:
      True{}
    case _:
      False{}

def cmp_is_gt(c: Cmp) -> Bool:
  match c:
    case GT{}:
      True{}
    case _:
      False{}

def extremum_values_go(
  +name: String,
  +values: List<&2, A.CypherValue>,
  +current: Maybe<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match values:
    case Nil{}:
      match current:
        case Some{value}:
          R.eval_ok{value}
        case None{}:
          R.eval_ok{A.cypher_null{}}
    case A.cypher_null{} <> rest:
      extremum_values_go(name, rest, current)
    case +value <> rest:
      match current:
        case None{}:
          extremum_values_go(name, rest, Some{value})
        case Some{+best}:
          # by Cypher's orderability (min over [1, 'a', [1, 2]] is [1, 2])
          +order = O.compare_values(value, best)
          Bool.pick(
            R.CypherEval<A.CypherValue>,
            Bool.or(Bool.and(String.eq(name, "min"), cmp_is_lt(order)), Bool.and(String.eq(name, "max"), cmp_is_gt(order))),
            extremum_values_go(name, rest, Some{value}),
            extremum_values_go(name, rest, Some{best})
          )

def select_distinct(
  +distinct: Bool,
  +values: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match distinct:
    case True{}:
      distinct_values(values)
    case False{}:
      values

def non_null_values_go(
  +values: List<&2, A.CypherValue>,
  +acc: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match values:
    case Nil{}:
      List.reverse(&2, A.CypherValue, acc)
    case A.cypher_null{} <> rest:
      non_null_values_go(rest, acc)
    case value <> rest:
      non_null_values_go(rest, value <> acc)

def count_non_null_values_go(
  +values: List<&2, A.CypherValue>,
  +count: U32
) -> U32:
  match values:
    case Nil{}:
      count
    case A.cypher_null{} <> rest:
      count_non_null_values_go(rest, count)
    case _ <> rest:
      count_non_null_values_go(rest, U32.add(count, 1))

def aggregate_selected_kind(
  +kind: CypherFunctionKind,
  +name: String,
  +selected: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match kind:
    case function_count{}:
      R.eval_ok{A.cypher_integer{count_non_null_values_go(selected, 0)}}
    case function_collect{}:
      R.eval_ok{A.cypher_list{non_null_values_go(selected, Nil{})}}
    case function_sum{}:
      sum_values_go(selected, A.cypher_integer{0}, FL.F64{0, 0}, False{}, False{})
    case function_avg{}:
      average_values_go(selected, FL.F64{0, 0}, 0)
    case function_min{}:
      extremum_values_go(name, selected, None{})
    case function_max{}:
      extremum_values_go(name, selected, None{})
    case _:
      R.eval_error{R.runtime_invalid_aggregate{name}}

def aggregate_kind(
  +kind: CypherFunctionKind,
  +name: String,
  +distinct: Bool,
  +values: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  aggregate_selected_kind(kind, name, select_distinct(distinct, values))

def aggregate_values(
  +name: String,
  distinct: Bool,
  values: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  aggregate_kind(function_kind(name), name, distinct, values)

def float_abs(+value: FL.F64) -> FL.F64:
  FL.abs(value)

def float_is_finite(+value: FL.F64) -> Bool:
  FL.is_finite(value)

def float_sqrt(+value: FL.F64) -> FL.F64:
  FL.sqrt(value)

def float_truncate(+value: FL.F64) -> FL.F64:
  FL.trunc(value)

def float_ceiling(+value: FL.F64) -> FL.F64:
  FL.ceil(value)

def float_floor(+value: FL.F64) -> FL.F64:
  FL.floor(value)

# halves away from zero
def float_round(+value: FL.F64) -> FL.F64:
  FL.round(value)

def is_numeric_value(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_float{_}:
      True{}
    case _:
      I.is_integer(value)

def percentile_values_go(
  +name: String,
  +values: List<&2, A.CypherValue>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match values:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case A.cypher_null{} <> rest:
      percentile_values_go(name, rest, acc)
    case value <> rest:
      Bool.pick(
        R.CypherEval<List<&2, A.CypherValue>>,
        is_numeric_value(value),
        percentile_values_go(name, rest, value <> acc),
        R.eval_error{R.runtime_invalid_aggregate{name}}
      )

def percentile_value_le(left: A.CypherValue, right: A.CypherValue) -> Bool:
  maybe_fold(
    R.CypherOrder,
    Bool,
    R.compare_values(left, right),
    False{},
    order => Bool.not(R.runtime_order_is_gt(order))
  )

def percentile_disc_at(
  +values: List<&2, A.CypherValue>,
  +index: U32
) -> R.CypherEval<A.CypherValue>:
  maybe_fold(
    A.CypherValue,
    R.CypherEval<A.CypherValue>,
    R.runtime_list_get(A.CypherValue, values, index),
    R.eval_error{R.runtime_invalid_aggregate{"percentiledisc"}},
    value => R.eval_ok{value}
  )

def percentile_disc(
  +values: List<&2, A.CypherValue>,
  +percentile: FL.F64
) -> R.CypherEval<A.CypherValue>:
  +count = R.runtime_list_length(A.CypherValue, values)
  +position = FL.mul(percentile, FL.sub(FL.from_u32(count), FL.F64{1072693248, 0}))
  +index = FL.to_u32(position)
  percentile_disc_at(values, index)

def number_as_float_value(value: A.CypherValue) -> FL.F64:
  maybe_fold(FL.F64, FL.F64, number_as_float(value), FL.F64{0, 0}, number => number)

def percentile_cont_values(
  left: Maybe<&2, A.CypherValue>,
  right: Maybe<&2, A.CypherValue>,
  +truncated: FL.F64,
  +position: FL.F64
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case Some{+left_value} Some{+right_value}:
      +fraction = FL.sub(position, truncated)
      +interpolated = FL.add(
        number_as_float_value(left_value),
        FL.mul(fraction, FL.sub(number_as_float_value(right_value), number_as_float_value(left_value)))
      )
      R.eval_ok{A.cypher_float{interpolated}}
    case _ _:
      R.eval_error{R.runtime_invalid_aggregate{"percentilecont"}}

def percentile_cont(
  +values: List<&2, A.CypherValue>,
  +percentile: FL.F64
) -> R.CypherEval<A.CypherValue>:
  +count = R.runtime_list_length(A.CypherValue, values)
  +position = FL.mul(percentile, FL.sub(FL.from_u32(count), FL.F64{1072693248, 0}))
  +lower = FL.to_u32(position)
  +truncated = FL.from_u32(lower)
  +upper = Bool.pick(
    U32,
    FL.gt(position, truncated),
    U32.add(lower, 1),
    lower
  )
  percentile_cont_values(
    R.runtime_list_get(A.CypherValue, values, lower),
    R.runtime_list_get(A.CypherValue, values, upper),
    truncated,
    position
  )

def percentile_cont_sorted(
  +values: List<&2, A.CypherValue>,
  +percentile: FL.F64
) -> R.CypherEval<A.CypherValue>:
  +count = R.runtime_list_length(A.CypherValue, values)
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    U32.is_eq(count, 0),
    R.eval_ok{A.cypher_null{}},
    percentile_cont(List.sort(~A.CypherValue, ~percentile_value_le, values), percentile)
  )

def percentile_disc_sorted(
  +values: List<&2, A.CypherValue>,
  +percentile: FL.F64
) -> R.CypherEval<A.CypherValue>:
  +count = R.runtime_list_length(A.CypherValue, values)
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    U32.is_eq(count, 0),
    R.eval_ok{A.cypher_null{}},
    percentile_disc(List.sort(~A.CypherValue, ~percentile_value_le, values), percentile)
  )

def eval_percentile_values(
  +name: String,
  +distinct: Bool,
  +values: List<&2, A.CypherValue>,
  +percentile: FL.F64
) -> R.CypherEval<A.CypherValue>:
  +selected = select_distinct(distinct, values)
  eval_fold(
    List<&2, A.CypherValue>,
    R.CypherEval<A.CypherValue>,
    percentile_values_go(name, selected, Nil{}),
    error => R.eval_error{error},
    +numeric => Bool.pick(
      R.CypherEval<A.CypherValue>,
      String.eq(name, "percentilecont"),
      percentile_cont_sorted(numeric, percentile),
      percentile_disc_sorted(numeric, percentile)
    )
  )

# --- Conversions and deterministic scalar functions -------------------------

def parse_float_text(+text: String) -> Maybe<&2, FL.F64>:
  FL.read(String.trim(text))

def float_to_integer.parts(negative: Bool, w: FL.W64) -> R.CypherEval<A.CypherValue>:
  FL.W64{high, low} = w
  checked_wide(I.from_parts_checked(I.parts(negative, high, low)))

def float_to_integer.m(m: Maybe<&2, FL.W64>, negative: Bool) -> R.CypherEval<A.CypherValue>:
  match m:
    case None{}:
      R.eval_error{R.runtime_integer_overflow{}}
    case Some{w}:
      float_to_integer.parts(negative, w)

def float_to_integer(+magnitude: FL.F64, negative: Bool) -> R.CypherEval<A.CypherValue>:
  float_to_integer.m(FL.to_w64(magnitude), negative)

def to_integer_float(+number: FL.F64) -> R.CypherEval<A.CypherValue>:
  +magnitude = float_abs(number)
  +negative = FL.lt(number, FL.F64{0, 0})
  +in_range = Bool.pick(Bool, negative, FL.le(magnitude, FL.F64{1138753536, 0}), FL.lt(magnitude, FL.F64{1138753536, 0}))
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    Bool.and(float_is_finite(number), in_range),
    float_to_integer(magnitude, negative),
    R.eval_error{R.runtime_type_error{"finite float in integer range", "float"}}
  )

def to_integer_string_fallback(+text: String) -> R.CypherEval<A.CypherValue>:
  maybe_fold(
    FL.F64,
    R.CypherEval<A.CypherValue>,
    parse_float_text(text),
    R.eval_ok{A.cypher_null{}},
    number => to_integer_float(number)
  )

def to_integer_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_integer{_}:
      R.eval_ok{value}
    case A.cypher_negative_integer{_}:
      R.eval_ok{value}
    case A.cypher_wide_integer{_, _, _}:
      R.eval_ok{value}
    case A.cypher_float{number}:
      to_integer_float(number)
    case A.cypher_string{text}:
      maybe_fold(
        A.CypherValue,
        R.CypherEval<A.CypherValue>,
        I.parse_integer_text(text),
        to_integer_string_fallback(text),
        number => R.eval_ok{number}
      )
    case _:
      type_error("number or string", value)

def to_float_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_float{_}:
      R.eval_ok{value}
    case A.cypher_integer{number}:
      R.eval_ok{A.cypher_float{FL.from_u32(number)}}
    case A.cypher_negative_integer{magnitude}:
      R.eval_ok{A.cypher_float{FL.sub(FL.F64{0, 0}, FL.from_u32(magnitude))}}
    case A.cypher_wide_integer{_, _, _}:
      R.eval_ok{A.cypher_float{I.integer_to_float(value)}}
    case A.cypher_string{text}:
      maybe_fold(
        FL.F64,
        R.CypherEval<A.CypherValue>,
        parse_float_text(text),
        R.eval_ok{A.cypher_null{}},
        +number => Bool.pick(R.CypherEval<A.CypherValue>, FL.eq(number, number), R.eval_ok{A.cypher_float{number}}, type_error("finite decimal string", value))
      )
    case _:
      type_error("number or string", value)

def to_string_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      maybe_fold(String, R.CypherEval<A.CypherValue>, R.scalar_string(value), type_error("scalar value", value), text => R.eval_ok{A.cypher_string{text}})

def coalesce_values(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case Nil{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_null{} <> rest:
      coalesce_values(rest)
    case value <> _:
      R.eval_ok{value}

def temporal_duration_named_opt(+opt: Maybe<&2, T.DurationParts>) -> R.CypherEval<A.CypherValue>:
  match opt:
    case None{}: R.eval_error{R.runtime_argument_error{"duration", "invalid duration string"}}
    case Some{p}: R.eval_ok{A.cypher_duration{T.duration_format(p)}}

def temporal_duration_named(+text: String) -> R.CypherEval<A.CypherValue>:
  temporal_duration_named_opt(T.duration_parse(text))

def temporal_named_kind(
  +kind: CypherFunctionKind,
  +name: String,
  +text: String
) -> R.CypherEval<A.CypherValue>:
  match kind:
    case function_date{}:
      R.eval_ok{A.cypher_date{T.normalize_date_string(text)}}
    case function_time{}:
      R.eval_ok{A.cypher_time{T.normalize_time_string(text)}}
    case function_local_datetime{}:
      R.eval_ok{A.cypher_local_datetime{T.normalize_datetime_string(text)}}
    case function_datetime{}:
      R.eval_ok{A.cypher_datetime{T.normalize_datetime_string(text)}}
    case function_timestamp{}:
      R.eval_ok{A.cypher_datetime{T.normalize_datetime_string(text)}}
    case function_local_time{}:
      R.eval_ok{A.cypher_local_time{T.normalize_time_string(text)}}
    case function_duration{}:
      temporal_duration_named(text)
    case _:
      R.eval_error{R.runtime_unknown_function{name}}

def temporal_named(+name: String, +text: String) -> R.CypherEval<A.CypherValue>:
  temporal_named_kind(function_kind(name), name, text)

def temporal_date_opt(+kind_name: String, +opt: Maybe<&2, String>) -> R.CypherEval<A.CypherValue>:
  match opt:
    case None{}: R.eval_error{R.runtime_argument_error{kind_name, "invalid temporal map"}}
    case Some{ds}: R.eval_ok{A.cypher_date{ds}}

def temporal_localdatetime_opt(+kind_name: String, +opt: Maybe<&2, String>) -> R.CypherEval<A.CypherValue>:
  match opt:
    case None{}: R.eval_error{R.runtime_argument_error{kind_name, "invalid temporal map"}}
    case Some{ts}: R.eval_ok{A.cypher_local_datetime{ts}}

def temporal_datetime_opt(+kind_name: String, +opt: Maybe<&2, String>, +tz: String) -> R.CypherEval<A.CypherValue>:
  match opt:
    case None{}: R.eval_error{R.runtime_argument_error{kind_name, "invalid temporal map"}}
    case Some{ts}: R.eval_ok{A.cypher_datetime{String.append(ts, tz)}}

def temporal_duration_opt(+kind_name: String, +opt: Maybe<&2, String>) -> R.CypherEval<A.CypherValue>:
  match opt:
    case None{}: R.eval_error{R.runtime_argument_error{kind_name, "invalid temporal map"}}
    case Some{ds}: R.eval_ok{A.cypher_duration{ds}}

def temporal_from_map_result(+kind_name: String, +entries: List<&2, A.CypherMapEntry>) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(kind_name, "date"),
    temporal_date_opt(kind_name, T.date_from_map_entries(entries)),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(kind_name, "localdatetime"),
    temporal_localdatetime_opt(kind_name, T.datetime_from_map_entries(entries)),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(kind_name, "datetime"),
    temporal_datetime_opt(kind_name, T.datetime_from_map_entries(entries), T.tz_suffix_from_map(entries)),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(kind_name, "localtime"),
    R.eval_ok{A.cypher_local_time{T.time_from_map_entries(entries)}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(kind_name, "time"),
    R.eval_ok{A.cypher_time{String.append(T.time_from_map_entries(entries), T.tz_suffix_from_map(entries))}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(kind_name, "duration"),
    temporal_duration_opt(kind_name, T.duration_from_map_entries(entries)),
    R.eval_error{R.runtime_argument_error{kind_name, "invalid temporal map"}}))))))

def temporal_date_part_go(+text: String, +acc: String) -> String:
  match text:
    case SNil{}:
      acc
    case SCon{c, tail}:
      Bool.pick(String, U32.is_eq(Char.to_u32(c), Char.to_u32('T')),
        acc,
        temporal_date_part_go(tail, String.append(acc, String.from_list([c]))))

def temporal_date_part(+text: String) -> String:
  temporal_date_part_go(text, "")

def temporal_time_part_go(+text: String, +seen_t: Bool) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{c, tail}:
      Bool.pick(String, seen_t,
        SCon{c, tail},
        Bool.pick(String, U32.is_eq(Char.to_u32(c), Char.to_u32('T')),
          temporal_time_part_go(tail, True{}),
          temporal_time_part_go(tail, False{})))

def temporal_time_part(+text: String) -> String:
  temporal_time_part_go(text, False{})

def temporal_to_localdatetime(+source_kind: String, +text: String) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "localdatetime"),
    R.eval_ok{A.cypher_local_datetime{text}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "datetime"),
    R.eval_ok{A.cypher_local_datetime{temporal_date_part(text) ++ "T" ++ T.strip_time_tz(temporal_time_part(text))}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "date"),
    R.eval_ok{A.cypher_local_datetime{T.normalize_date_string(text) ++ "T00:00"}},
    R.eval_error{R.runtime_argument_error{"localdatetime", "invalid temporal conversion"}})))

def temporal_to_datetime(+source_kind: String, +text: String) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "datetime"),
    R.eval_ok{A.cypher_datetime{text}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "localdatetime"),
    R.eval_ok{A.cypher_datetime{text ++ "Z"}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "date"),
    R.eval_ok{A.cypher_datetime{T.normalize_date_string(text) ++ "T00:00Z"}},
    R.eval_error{R.runtime_argument_error{"datetime", "invalid temporal conversion"}})))

def temporal_to_localtime(+source_kind: String, +text: String) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "localtime"),
    R.eval_ok{A.cypher_local_time{text}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "time"),
    R.eval_ok{A.cypher_local_time{T.strip_time_tz(text)}},
  Bool.pick(R.CypherEval<A.CypherValue>, Bool.or(String.eq(source_kind, "localdatetime"), String.eq(source_kind, "datetime")),
    R.eval_ok{A.cypher_local_time{T.strip_time_tz(temporal_time_part(text))}},
    R.eval_error{R.runtime_argument_error{"localtime", "invalid temporal conversion"}})))

def temporal_to_time(+source_kind: String, +text: String) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "time"),
    R.eval_ok{A.cypher_time{text}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "localtime"),
    R.eval_ok{A.cypher_time{text ++ "Z"}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "localdatetime"),
    R.eval_ok{A.cypher_time{temporal_time_part(text) ++ "Z"}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "datetime"),
    R.eval_ok{A.cypher_time{temporal_time_part(text)}},
    R.eval_error{R.runtime_argument_error{"time", "invalid temporal conversion"}}))))

def temporal_from_temporal(+target: String, +source_kind: String, +text: String) -> R.CypherEval<A.CypherValue>:
  +tgt = String.to_lower(target)
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(tgt, "date"),
    R.eval_ok{A.cypher_date{T.normalize_date_string(temporal_date_part(text))}},
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(tgt, "localdatetime"),
    temporal_to_localdatetime(source_kind, text),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(tgt, "datetime"),
    temporal_to_datetime(source_kind, text),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(tgt, "localtime"),
    temporal_to_localtime(source_kind, text),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(tgt, "time"),
    temporal_to_time(source_kind, text),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(tgt, "duration"),
    Bool.pick(R.CypherEval<A.CypherValue>, String.eq(source_kind, "duration"),
      temporal_duration_named(text),
      R.eval_error{R.runtime_argument_error{target, "invalid temporal conversion"}}),
    R.eval_error{R.runtime_argument_error{target, "invalid temporal conversion"}}))))))

def temporal_constructor(
  +name: String,
  +default: String,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match args:
    case Nil{}:
      temporal_named(name, default)
    case [A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_string{text}]:
      temporal_named(name, text)
    case [A.cypher_map{entries}]:
      temporal_from_map_result(String.to_lower(name), entries)
    case [A.cypher_date{text}]:
      temporal_from_temporal(name, "date", text)
    case [A.cypher_local_datetime{text}]:
      temporal_from_temporal(name, "localdatetime", text)
    case [A.cypher_datetime{text}]:
      temporal_from_temporal(name, "datetime", text)
    case [A.cypher_local_time{text}]:
      temporal_from_temporal(name, "localtime", text)
    case [A.cypher_time{text}]:
      temporal_from_temporal(name, "time", text)
    case [value]:
      type_error("string, map, or null", value)
    case _:
      arity_error(name, 1, R.runtime_list_length(A.CypherValue, args))

def temporal_kind(
  +kind: CypherFunctionKind,
  +name: String,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match kind:
    case function_date{}:
      temporal_constructor("date", "1970-01-01", args)
    case function_time{}:
      temporal_constructor("time", "00:00:00Z", args)
    case function_datetime{}:
      temporal_constructor("datetime", "1970-01-01T00:00:00Z", args)
    case function_timestamp{}:
      temporal_constructor("timestamp", "1970-01-01T00:00:00Z", args)
    case function_local_datetime{}:
      temporal_constructor("localdatetime", "1970-01-01T00:00:00", args)
    case function_local_time{}:
      temporal_constructor("localtime", "00:00:00", args)
    case function_duration{}:
      temporal_constructor("duration", "PT0S", args)
    case _:
      R.eval_error{R.runtime_unknown_function{name}}

def temporal_value(
  +name: String,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  temporal_kind(function_kind(name), name, args)

# --- Scalar and graph functions ---------------------------------------------

def endpoint(
  +db: R.CypherDatabase,
  +id: String
) -> R.CypherEval<A.CypherValue>:
  maybe_fold(A.CypherNodeValue, R.CypherEval<A.CypherValue>, R.node_get_by_id(id, db), R.eval_error{R.runtime_missing_graph_entity{"node", id}}, node => R.eval_ok{A.cypher_node{node}})

def function_entity_id(+value: A.CypherValue) -> R.CypherEval<String>:
  match value:
    case A.cypher_node{A.cypher_node_value{id, _, _}}:
      R.eval_ok{id}
    case A.cypher_relationship{A.cypher_relationship_value{id, _, _, _, _}}:
      R.eval_ok{id}
    case _:
      R.eval_error{R.runtime_type_error{"node or relationship", R.value_type(value)}}

def function_properties(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_node{A.cypher_node_value{_, _, properties}}:
      R.eval_ok{A.cypher_map{properties}}
    case A.cypher_relationship{A.cypher_relationship_value{_, _, _, _, properties}}:
      R.eval_ok{A.cypher_map{properties}}
    case A.cypher_map{_}:
      R.eval_ok{value}
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      type_error("node or relationship", value)

def path_items(+value: A.CypherValue) -> R.CypherEval<List<&2, A.CypherValue>>:
  match value:
    case A.cypher_path{items}:
      R.eval_ok{items}
    case A.cypher_list{items}:
      R.eval_ok{items}
    case _:
      R.eval_error{R.runtime_type_error{"path or list", R.value_type(value)}}

def function_aggregate(
  +name: String,
  +distinct: Bool,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_list{values}]:
      aggregate_values(name, distinct, values)
    case [value]:
      aggregate_values(name, distinct, [value])
    case _:
      arity_error(name, 1, R.runtime_list_length(A.CypherValue, args))

def head_missing(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_list{_}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{_}:
      R.eval_ok{A.cypher_null{}}
    case _:
      type_error("list or string", value)

def last_missing(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_list{_}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{_}:
      R.eval_ok{A.cypher_null{}}
    case _:
      type_error("list or string", value)

def argument_error(+name: String, +message: String) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_argument_error{name, message}}

def apply_unary_function(
  +name: String,
  +args: List<&2, A.CypherValue>,
  apply: A.CypherValue -> R.CypherEval<A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match args:
    case [value]:
      apply(value)
    case _:
      arity_error(name, 1, R.runtime_list_length(A.CypherValue, args))

def abs_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_integer{_}:
      R.eval_ok{value}
    case A.cypher_negative_integer{magnitude}:
      R.eval_ok{A.cypher_integer{magnitude}}
    case A.cypher_wide_integer{True{}, _, _}:
      checked_wide(I.integer_negate(value))
    case A.cypher_wide_integer{False{}, _, _}:
      R.eval_ok{value}
    case A.cypher_float{number}:
      R.eval_ok{A.cypher_float{float_abs(number)}}
    case _:
      type_error("number", value)

def sign_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_float{number}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        FL.lt(number, FL.F64{0, 0}),
        R.eval_ok{A.cypher_negative_integer{1}},
        Bool.pick(R.CypherEval<A.CypherValue>, FL.gt(number, FL.F64{0, 0}), R.eval_ok{A.cypher_integer{1}}, R.eval_ok{A.cypher_integer{0}})
      )
    case _:
      maybe_fold(
        I.CypherIntegerOrder,
        R.CypherEval<A.CypherValue>,
        I.integer_compare(value, A.cypher_integer{0}),
        type_error("number", value),
        +comparison => Bool.pick(
          R.CypherEval<A.CypherValue>,
          I.integer_order_is_lt(comparison),
          R.eval_ok{A.cypher_negative_integer{1}},
          Bool.pick(R.CypherEval<A.CypherValue>, I.integer_order_is_gt(comparison), R.eval_ok{A.cypher_integer{1}}, R.eval_ok{A.cypher_integer{0}})
        )
      )

def to_boolean_text(lower: String) -> R.CypherEval<A.CypherValue>:
  match lower:
    case "true":
      R.eval_ok{A.cypher_bool{True{}}}
    case "false":
      R.eval_ok{A.cypher_bool{False{}}}
    case _:
      R.eval_ok{A.cypher_null{}}

def to_boolean_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_bool{_}:
      R.eval_ok{value}
    case A.cypher_string{text}:
      to_boolean_text(String.to_lower(String.trim(text)))
    case _:
      type_error("boolean or string", value)

def reverse_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_list{items}:
      R.eval_ok{A.cypher_list{List.reverse(&2, A.CypherValue, items)}}
    case A.cypher_string{text}:
      R.eval_ok{A.cypher_string{I.string_reverse(text)}}
    case _:
      type_error("list or string", value)

def float_math_value(
  +value: A.CypherValue,
  math: FL.F64 -> FL.F64
) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      maybe_fold(FL.F64, R.CypherEval<A.CypherValue>, number_as_float(value), type_error("number", value), number => R.eval_ok{A.cypher_float{math(number)}})

def list_has_null(+values: List<&2, A.CypherValue>) -> Bool:
  match values:
    case Nil{}:
      False{}
    case A.cypher_null{} <> rest:
      True{}
    case _ <> rest:
      list_has_null(rest)

def range_argument_error_list() -> R.CypherEval<List<&2, A.CypherValue>>:
  R.eval_error{R.runtime_argument_error{"range", "integer arguments required"}}

# When the fuel runs out: the values so far if the range was capped (stop_ok), else an error.
def range_values_stop(stop_ok: Bool, acc: List<&2, A.CypherValue>) -> R.CypherEval<List<&2, A.CypherValue>>:
  match stop_ok:
    case True{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case False{}:
      R.eval_error{R.runtime_fuel_exhausted{}}

def range_values_go(
  +fuel: Nat,
  +current: A.CypherValue,
  +end: A.CypherValue,
  +step: A.CypherValue,
  +acc: List<&2, A.CypherValue>,
  stop_ok: Bool
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match fuel:
    case 0n:
      range_values_stop(stop_ok, acc)
    case 1n+next_fuel:
      maybe_fold(
        I.CypherIntegerOrder,
        R.CypherEval<List<&2, A.CypherValue>>,
        I.integer_compare(step, A.cypher_integer{0}),
        range_argument_error_list(),
        +step_cmp => maybe_fold(
          I.CypherIntegerOrder,
          R.CypherEval<List<&2, A.CypherValue>>,
          I.integer_compare(current, end),
          range_argument_error_list(),
          +current_cmp =>
            +forward = I.integer_order_is_gt(step_cmp)
            +keep_going = Bool.pick(Bool, forward, I.integer_order_is_lte(current_cmp), I.integer_order_is_gte(current_cmp))
            Bool.pick(
              R.CypherEval<List<&2, A.CypherValue>>,
              keep_going,
              eval_fold(
                A.CypherValue,
                R.CypherEval<List<&2, A.CypherValue>>,
                checked_wide(I.integer_add(current, step)),
                error => R.eval_error{error},
                next => range_values_go(next_fuel, next, end, step, current <> acc, stop_ok)
              ),
              R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
            )
        )
      )

def range_value_step(
  +start: A.CypherValue,
  +end: A.CypherValue,
  +step: A.CypherValue,
  fuel: Nat,
  stop_ok: Bool
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    list_has_null([start, end, step]),
    R.eval_ok{A.cypher_null{}},
    Bool.pick(
      R.CypherEval<A.CypherValue>,
      Bool.and(I.is_integer(start), Bool.and(I.is_integer(end), I.is_integer(step))),
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        I.is_zero(step),
        argument_error("range", "step must not be zero"),
        eval_fold(
          List<&2, A.CypherValue>,
          R.CypherEval<A.CypherValue>,
          range_values_go(fuel, start, end, step, Nil{}, stop_ok),
          error => R.eval_error{error},
          values => R.eval_ok{A.cypher_list{values}}
        )
      ),
      argument_error("range", "integer arguments required")
    )
  )

def range_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [start, end]:
      range_value_step(start, end, A.cypher_integer{1}, 1073741824n, False{})
    case [start, end, step]:
      range_value_step(start, end, step, 1073741824n, False{})
    case _:
      arity_error("range", 2, R.runtime_list_length(A.CypherValue, args))

# range(...) cut to its first `cap` values (for an UNWIND whose rows past `cap` are never read)
def range_value_capped(+args: List<&2, A.CypherValue>, cap: Nat) -> R.CypherEval<A.CypherValue>:
  match args:
    case [start, end]:
      range_value_step(start, end, A.cypher_integer{1}, cap, True{})
    case [start, end, step]:
      range_value_step(start, end, step, cap, True{})
    case _:
      arity_error("range", 2, R.runtime_list_length(A.CypherValue, args))

def is_range_name(name: String) -> Bool:
  String.eq(String.to_lower(name), "range")

def split_separator(text: String, separator: String) -> R.CypherEval<A.CypherValue>:
  match separator:
    case SCon{head, SNil{}}:
      R.eval_ok{A.cypher_list{R.runtime_list_map(String, A.CypherValue, part => A.cypher_string{part}, String.split(text, head))}}
    case _:
      argument_error("split", "delimiter must be one character")

def split_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}, _]:
      R.eval_ok{A.cypher_null{}}
    case [_, A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_string{text}, A.cypher_string{separator}]:
      split_separator(text, separator)
    case [value, _]:
      type_error("string", value)
    case [_, value]:
      type_error("string", value)
    case _:
      arity_error("split", 2, R.runtime_list_length(A.CypherValue, args))

def nonnegative_index(+value: A.CypherValue) -> Maybe<&2, U32>:
  match value:
    case A.cypher_integer{number}:
      Some{number}
    case _:
      None{}

def substring_apply(
  +text: String,
  +start: U32,
  +length: Maybe<&2, U32>
) -> A.CypherValue:
  match length:
    case None{}:
      A.cypher_string{String.drop(text, U32.to_nat(start))}
    case Some{count}:
      A.cypher_string{String.take(String.drop(text, U32.to_nat(start)), U32.to_nat(count))}

def substring_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}, _]:
      R.eval_ok{A.cypher_null{}}
    case [_, A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_null{}, _, _]:
      R.eval_ok{A.cypher_null{}}
    case [_, _, A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_string{text}, start]:
      maybe_fold(U32, R.CypherEval<A.CypherValue>, nonnegative_index(start), argument_error("substring", "start must be a non-negative integer"), number => R.eval_ok{substring_apply(text, number, None{})})
    case [A.cypher_string{text}, start, length]:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        nonnegative_index(start),
        argument_error("substring", "start and length must be non-negative integers"),
        start_number => maybe_fold(
          U32,
          R.CypherEval<A.CypherValue>,
          nonnegative_index(length),
          argument_error("substring", "start and length must be non-negative integers"),
          length_number => R.eval_ok{substring_apply(text, start_number, Some{length_number})}
        )
      )
    case [value, _]:
      type_error("string", value)
    case [_, value]:
      type_error("integer", value)
    case _:
      arity_error("substring", 2, R.runtime_list_length(A.CypherValue, args))

def to_lower_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{text}:
      R.eval_ok{A.cypher_string{String.to_lower(text)}}
    case _:
      type_error("string", value)

# Entities deleted earlier in the query are marked by an id prefixed by
# "deleted:" (see BasicUpdateEval.mark_deleted_state).
def entity_deleted(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_node{A.cypher_node_value{id, _, _}}:
      String.starts_with(id, "deleted:")
    case A.cypher_relationship{A.cypher_relationship_value{id, _, _, _, _}}:
      String.starts_with(id, "deleted:")
    case _:
      False{}

def deleted_entity_access() -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_semantic_error{"EntityNotFound", "DeletedEntityAccess"}}

def property_value(+value: A.CypherValue, +name: String) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    entity_deleted(value),
    deleted_entity_access(),
    maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.property_get(value, name), R.eval_ok{A.cypher_null{}}, property => R.eval_ok{property})
  )

def apply_function_kind(
  +kind: CypherFunctionKind,
  +original_name: String,
  +name: String,
  +distinct: Bool,
  +args: List<&2, A.CypherValue>,
  +db: R.CypherDatabase
) -> R.CypherEval<A.CypherValue>:
  match kind:
        case function_count{}:
          function_aggregate(name, distinct, args)
        case function_sum{}:
          function_aggregate(name, distinct, args)
        case function_avg{}:
          function_aggregate(name, distinct, args)
        case function_min{}:
          function_aggregate(name, distinct, args)
        case function_max{}:
          function_aggregate(name, distinct, args)
        case function_collect{}:
          function_aggregate(name, distinct, args)
        case function_size{}:
          match args:
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              maybe_fold(U32, R.CypherEval<A.CypherValue>, R.size_value(value), type_error("sized value", value), size => R.eval_ok{A.cypher_integer{size}})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_head{}:
          match args:
            case [value]:
              maybe_fold(
                A.CypherValue,
                R.CypherEval<A.CypherValue>,
                R.head_value(value),
                head_missing(value),
                item => R.eval_ok{item}
              )
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_last{}:
          match args:
            case [value]:
              maybe_fold(
                A.CypherValue,
                R.CypherEval<A.CypherValue>,
                R.last_value(value),
                last_missing(value),
                item => R.eval_ok{item}
              )
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_tail{}:
          match args:
            case [value]:
              maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.tail_value(value), type_error("list or string", value), tail => R.eval_ok{tail})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_keys{}:
          match args:
            case [A.cypher_map{entries}]:
              R.eval_ok{A.cypher_list{R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(entries))}}
            case [A.cypher_node{A.cypher_node_value{_, _, properties}}]:
              R.eval_ok{A.cypher_list{R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(properties))}}
            case [A.cypher_relationship{A.cypher_relationship_value{_, _, _, _, properties}}]:
              R.eval_ok{A.cypher_list{R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(properties))}}
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("map, node, or relationship", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_labels{}:
          match args:
            case [A.cypher_node{A.cypher_node_value{id, labels, _}}]:
              Bool.pick(
                R.CypherEval<A.CypherValue>,
                String.starts_with(id, "deleted:"),
                deleted_entity_access(),
                R.eval_ok{A.cypher_list{R.runtime_list_map(String, A.CypherValue, label => A.cypher_string{label}, labels)}}
              )
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("node", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_type{}:
          match args:
            case [A.cypher_relationship{A.cypher_relationship_value{_, kind, _, _, _}}]:
              R.eval_ok{A.cypher_string{kind}}
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("relationship", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_id{}:
          match args:
            case [value]:
              eval_fold(String, R.CypherEval<A.CypherValue>, function_entity_id(value), error => R.eval_error{error}, id => R.eval_ok{A.cypher_string{id}})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_properties{}:
          match args:
            case [value]:
              function_properties(value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_start_node{}:
          match args:
            case [A.cypher_relationship{A.cypher_relationship_value{_, _, start, _, _}}]:
              endpoint(db, start)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("relationship", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_end_node{}:
          match args:
            case [A.cypher_relationship{A.cypher_relationship_value{_, _, _, end, _}}]:
              endpoint(db, end)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("relationship", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_nodes{}:
          match args:
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              eval_fold(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, path_items(value), error => R.eval_error{error}, items => R.eval_ok{A.cypher_list{R.path_nodes(items)}})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_relationships{}:
          match args:
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              eval_fold(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, path_items(value), error => R.eval_error{error}, items => R.eval_ok{A.cypher_list{R.path_relationships(items)}})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_length{}:
          match args:
            case [A.cypher_path{items}]:
              R.eval_ok{A.cypher_integer{R.runtime_list_length(A.CypherValue, R.path_relationships(items))}}
            case [value]:
              maybe_fold(U32, R.CypherEval<A.CypherValue>, R.size_value(value), type_error("path, list, or string", value), size => R.eval_ok{A.cypher_integer{size}})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_to_integer{}:
          match args:
            case [value]:
              to_integer_value(value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_to_float{}:
          match args:
            case [value]:
              to_float_value(value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_to_string{}:
          match args:
            case [value]:
              to_string_value(value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_coalesce{}:
          match args:
            case Nil{}:
              arity_error(original_name, 1, 0)
            case _:
              coalesce_values(args)
        case function_all{}:
          match args:
            case [A.cypher_list{values}]:
              all_values(values)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("list of predicate results", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_none{}:
          match args:
            case [A.cypher_list{values}]:
              none_values(values)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("list of predicate results", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_single{}:
          match args:
            case [A.cypher_list{values}]:
              single_values(values)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              type_error("list of predicate results", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_abs{}:
          apply_unary_function(original_name, args, value => abs_value(value))
        case function_sign{}:
          apply_unary_function(original_name, args, value => sign_value(value))
        case function_to_boolean{}:
          apply_unary_function(original_name, args, value => to_boolean_value(value))
        case function_reverse{}:
          apply_unary_function(original_name, args, value => reverse_value(value))
        case function_range{}:
          range_value(args)
        case function_rand{}:
          match args:
            case Nil{}:
              R.eval_ok{A.cypher_float{FL.F64{0, 0}}}
            case _:
              arity_error(original_name, 0, R.runtime_list_length(A.CypherValue, args))
        case function_sqrt{}:
          apply_unary_function(original_name, args, value => float_math_value(value, number => float_sqrt(number)))
        case function_ceiling{}:
          apply_unary_function(original_name, args, value => float_math_value(value, number => float_ceiling(number)))
        case function_floor{}:
          apply_unary_function(original_name, args, value => float_math_value(value, number => float_floor(number)))
        case function_round{}:
          apply_unary_function(original_name, args, value => float_math_value(value, number => float_round(number)))
        case function_split{}:
          split_value(args)
        case function_substring{}:
          substring_value(args)
        case function_to_lower{}:
          apply_unary_function(original_name, args, value => to_lower_value(value))
        case function_date{}:
          temporal_value(name, args)
        case function_time{}:
          temporal_value(name, args)
        case function_datetime{}:
          temporal_value(name, args)
        case function_timestamp{}:
          temporal_value(name, args)
        case function_local_datetime{}:
          temporal_value(name, args)
        case function_local_time{}:
          temporal_value(name, args)
        case function_duration{}:
          temporal_value(name, args)
        case _:
          R.eval_error{R.runtime_unknown_function{original_name}}

def apply_any_function(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_list{values}]:
      any_values(values)
    case [value]:
      type_error("list of predicate results", value)
    case _:
      arity_error("any", 1, R.runtime_list_length(A.CypherValue, args))

def temporal_namespace_error(+name: String) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_argument_error{name, "unsupported temporal namespace operation"}}

def duration_between_result(r: Maybe<&2, String>) -> R.CypherEval<A.CypherValue>:
  match r:
    case Some{text}:
      R.eval_ok{A.cypher_duration{text}}
    case None{}:
      R.eval_error{R.runtime_argument_error{"duration.between", "unsupported temporal operands"}}

def duration_between_values(+a: A.CypherValue, +b: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match a b:
    case A.cypher_null{} _: R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}: R.eval_ok{A.cypher_null{}}
    case a2 b2: duration_between_result(T.duration_between(a2, b2))

def apply_duration_between_ns(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [a, b]: duration_between_values(a, b)
    case _: arity_error("duration.between", 2, R.runtime_list_length(A.CypherValue, args))

def duration_inmonths_result(r: Maybe<&2, String>) -> R.CypherEval<A.CypherValue>:
  match r:
    case Some{text}:
      R.eval_ok{A.cypher_duration{text}}
    case None{}:
      R.eval_error{R.runtime_argument_error{"duration.inMonths", "unsupported temporal operands"}}

def duration_inmonths_values(+a: A.CypherValue, +b: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match a b:
    case A.cypher_null{} _: R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}: R.eval_ok{A.cypher_null{}}
    case a2 b2: duration_inmonths_result(T.duration_in_months(a2, b2))

def apply_duration_inmonths_ns(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [a, b]: duration_inmonths_values(a, b)
    case _: arity_error("duration.inMonths", 2, R.runtime_list_length(A.CypherValue, args))

def duration_indays_result(r: Maybe<&2, String>) -> R.CypherEval<A.CypherValue>:
  match r:
    case Some{text}:
      R.eval_ok{A.cypher_duration{text}}
    case None{}:
      R.eval_error{R.runtime_argument_error{"duration.inDays", "unsupported temporal operands"}}

def duration_indays_values(+a: A.CypherValue, +b: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match a b:
    case A.cypher_null{} _: R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}: R.eval_ok{A.cypher_null{}}
    case a2 b2: duration_indays_result(T.duration_in_days(a2, b2))

def apply_duration_indays_ns(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [a, b]: duration_indays_values(a, b)
    case _: arity_error("duration.inDays", 2, R.runtime_list_length(A.CypherValue, args))

def duration_inseconds_result(r: Maybe<&2, String>) -> R.CypherEval<A.CypherValue>:
  match r:
    case Some{text}:
      R.eval_ok{A.cypher_duration{text}}
    case None{}:
      R.eval_error{R.runtime_argument_error{"duration.inSeconds", "unsupported temporal operands"}}

def duration_inseconds_values(+a: A.CypherValue, +b: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match a b:
    case A.cypher_null{} _: R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}: R.eval_ok{A.cypher_null{}}
    case a2 b2: duration_inseconds_result(T.duration_in_seconds(a2, b2))

def apply_duration_inseconds_ns(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [a, b]: duration_inseconds_values(a, b)
    case _: arity_error("duration.inSeconds", 2, R.runtime_list_length(A.CypherValue, args))

def truncate_date_value(+unit: String, +other: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match other:
    case A.cypher_date{d}:
      temporal_add_result(T.date_truncate(unit, d), text => A.cypher_date{text})
    case A.cypher_local_datetime{d}:
      temporal_add_result(T.date_truncate(unit, temporal_date_part(d)), text => A.cypher_date{text})
    case A.cypher_datetime{d}:
      temporal_add_result(T.date_truncate(unit, temporal_date_part(d)), text => A.cypher_date{text})
    case _:
      R.eval_error{R.runtime_argument_error{"date.truncate", "unsupported temporal operand"}}

def apply_truncate_ns(+ns_name: String, +args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_string{unit}, other]:
      Bool.pick(R.CypherEval<A.CypherValue>, String.eq(ns_name, "date.truncate"),
        truncate_date_value(unit, other),
        temporal_namespace_error(ns_name))
    case [A.cypher_string{unit}, other, A.cypher_map{_}]:
      Bool.pick(R.CypherEval<A.CypherValue>, String.eq(ns_name, "date.truncate"),
        truncate_date_value(unit, other),
        temporal_namespace_error(ns_name))
    case _:
      temporal_namespace_error(ns_name)

def apply_temporal_namespace_function(
  +name: String,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(name, "duration.between"),
    apply_duration_between_ns(args),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(name, "duration.inmonths"),
    apply_duration_inmonths_ns(args),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(name, "duration.indays"),
    apply_duration_indays_ns(args),
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(name, "duration.inseconds"),
    apply_duration_inseconds_ns(args),
  Bool.pick(R.CypherEval<A.CypherValue>, Bool.or(String.eq(name, "date.truncate"), Bool.or(String.eq(name, "localtime.truncate"), Bool.or(String.eq(name, "time.truncate"), Bool.or(String.eq(name, "localdatetime.truncate"), String.eq(name, "datetime.truncate"))))),
    apply_truncate_ns(name, args),
    temporal_namespace_error(name))))))

def is_temporal_namespace(+name: String) -> Bool:
  Bool.or(String.starts_with(name, "date."),
  Bool.or(String.starts_with(name, "datetime."),
  Bool.or(String.starts_with(name, "localdatetime."),
  Bool.or(String.starts_with(name, "time."),
  Bool.or(String.starts_with(name, "localtime."),
         String.starts_with(name, "duration."))))))

def apply_function(
  +original_name: String,
  +distinct: Bool,
  +args: List<&2, A.CypherValue>,
  +db: R.CypherDatabase
) -> R.CypherEval<A.CypherValue>:
  +name = String.to_lower(original_name)
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    Bool.and(distinct, Bool.not(is_aggregate(name))),
    R.eval_error{R.runtime_distinct_non_aggregate{original_name}},
    Bool.pick(
      R.CypherEval<A.CypherValue>,
      String.eq(name, "any"),
      apply_any_function(args),
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        is_temporal_namespace(name),
        apply_temporal_namespace_function(name, args),
        apply_function_kind(function_kind(name), original_name, name, distinct, args, db)
      )
    )
  )

# --- rand() -------------------------------------------------------------------
# A law must be checkable, so rand() is a deterministic function of the row:
# a cheap hash of its bindings, turned into a float in [0.25, 1) (20 bits of
# mantissa, one bit choosing the binade). Rows, and the elements a
# comprehension walks, get different values. It costs a few word operations
# per call (the checker pays ~0.7 ms each).

def rand_value_code(value: A.CypherValue) -> U32:
  match value:
    case A.cypher_integer{n}:
      U32.add(U32.mul(n, 2), 1)
    case A.cypher_negative_integer{n}:
      U32.add(U32.mul(n, 3), 7)
    case A.cypher_float{FL.F64{hi, lo}}:
      U32.xor(hi, lo)
    case A.cypher_string{_}:
      11
    case A.cypher_bool{True{}}:
      13
    case A.cypher_bool{False{}}:
      17
    case A.cypher_null{}:
      19
    case A.cypher_list{_}:
      23
    case A.cypher_map{_}:
      29
    case _:
      41

def rand_hash(env: List<&2, R.CypherBinding>, +h: U32) -> U32:
  match env:
    case Nil{}:
      h
    case R.cypher_binding{_, value} <> rest:
      rand_hash(rest, U32.add(U32.mul(h, 1000003), U32.add(rand_value_code(value), 1)))

def rand_float(h: U32) -> FL.F64:
  +g = U32.mul(h, 2654435761)
  FL.F64{U32.or(U32.and(g, 1048575), Bool.pick(U32, U32.is_ge(g, 2147483648), 1071644672, 1070596096)), 0}

def is_rand_call(name: String, args: List<&2, A.CypherValue>) -> Bool:
  match args:
    case Nil{}:
      String.eq(String.to_lower(name), "rand")
    case _:
      False{}

# --- Fuel-first evaluator ----------------------------------------------------

type CypherEvalMode is Data:
  eval_expr_mode{expr: A.CypherExpr}
  eval_unary_after{result: R.CypherEval<A.CypherValue>, op: A.CypherUnaryOp}
  eval_is_null_after{result: R.CypherEval<A.CypherValue>, negate: Bool}
  eval_binary_left_after{result: R.CypherEval<A.CypherValue>, op: A.CypherBinaryOp, right: A.CypherExpr}
  eval_binary_after{result: R.CypherEval<A.CypherValue>, op: A.CypherBinaryOp, right: A.CypherExpr}
  eval_binary_apply_after{result: R.CypherEval<A.CypherValue>, op: A.CypherBinaryOp, left: A.CypherValue}
  eval_property_after{result: R.CypherEval<A.CypherValue>, name: String}
  eval_label_after{result: R.CypherEval<A.CypherValue>, label: String}
  eval_index_base_after{result: R.CypherEval<A.CypherValue>, index: A.CypherExpr}
  eval_index_after{result: R.CypherEval<A.CypherValue>, base: A.CypherValue}
  eval_slice_base_after{result: R.CypherEval<A.CypherValue>, start: Maybe<&2, A.CypherExpr>, stop: Maybe<&2, A.CypherExpr>, step: Maybe<&2, A.CypherExpr>}
  eval_slice_stage{base: A.CypherValue, start: Maybe<&2, A.CypherExpr>, stop: Maybe<&2, A.CypherExpr>, step: Maybe<&2, A.CypherExpr>, stage: U32, start_value: CypherSliceBound, stop_value: CypherSliceBound, step_value: CypherSliceBound}
  eval_slice_after{result: R.CypherEval<A.CypherValue>, base: A.CypherValue, start: Maybe<&2, A.CypherExpr>, stop: Maybe<&2, A.CypherExpr>, step: Maybe<&2, A.CypherExpr>, stage: U32, start_value: CypherSliceBound, stop_value: CypherSliceBound, step_value: CypherSliceBound}
  eval_list_items{items: List<&2, A.CypherExpr>, acc: List<&2, A.CypherValue>}
  eval_list_item_after{result: R.CypherEval<A.CypherValue>, items: List<&2, A.CypherExpr>, acc: List<&2, A.CypherValue>}
  eval_map_items{items: List<&2, A.CypherMapEntryExpr>, acc: List<&2, A.CypherMapEntry>}
  eval_map_item_after{result: R.CypherEval<A.CypherValue>, key: String, items: List<&2, A.CypherMapEntryExpr>, acc: List<&2, A.CypherMapEntry>}
  eval_args_items{name: String, distinct: Bool, items: List<&2, A.CypherExpr>, acc: List<&2, A.CypherValue>}
  eval_args_item_after{result: R.CypherEval<A.CypherValue>, name: String, distinct: Bool, items: List<&2, A.CypherExpr>, acc: List<&2, A.CypherValue>}
  eval_function_after{result: R.CypherEval<List<&2, A.CypherValue>>, name: String, distinct: Bool}
  eval_case_input_after{result: R.CypherEval<A.CypherValue>, branches: List<&2, A.CypherCaseBranch>, fallback: Maybe<&2, A.CypherExpr>}
  eval_case_branches{input: Maybe<&2, A.CypherValue>, branches: List<&2, A.CypherCaseBranch>, fallback: Maybe<&2, A.CypherExpr>}
  eval_case_when_after{result: R.CypherEval<A.CypherValue>, input: Maybe<&2, A.CypherValue>, branch: A.CypherCaseBranch, branches: List<&2, A.CypherCaseBranch>, fallback: Maybe<&2, A.CypherExpr>}
  eval_comprehension_list_after{result: R.CypherEval<A.CypherValue>, variable: String, where_expr: Maybe<&2, A.CypherExpr>, projection: A.CypherExpr}
  eval_comprehension_items{variable: String, items: List<&2, A.CypherValue>, where_expr: Maybe<&2, A.CypherExpr>, projection: A.CypherExpr, acc: List<&2, A.CypherValue>}
  eval_comprehension_where_after{result: R.CypherEval<A.CypherValue>, variable: String, item: A.CypherValue, items: List<&2, A.CypherValue>, where_expr: Maybe<&2, A.CypherExpr>, projection: A.CypherExpr, acc: List<&2, A.CypherValue>}
  eval_comprehension_projection_after{result: R.CypherEval<A.CypherValue>, variable: String, items: List<&2, A.CypherValue>, where_expr: Maybe<&2, A.CypherExpr>, projection: A.CypherExpr, acc: List<&2, A.CypherValue>}

def quantifier_function_name(+kind: A.CypherQuantifierKind) -> String:
  match kind:
    case A.quantifier_none{}:
      "none"
    case A.quantifier_all{}:
      "all"
    case A.quantifier_any{}:
      "any"
    case A.quantifier_single{}:
      "single"

def apply_label_test(
  +base: A.CypherValue,
  +label: String
) -> R.CypherEval<A.CypherValue>:
  match base:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_node{A.cypher_node_value{_, labels, _}}:
      R.eval_ok{A.cypher_bool{List.contains(~String, ~String.eq, labels, label)}}
    # on a relationship, r:T tests its type
    case A.cypher_relationship{A.cypher_relationship_value{_, kind, _, _, _}}:
      R.eval_ok{A.cypher_bool{String.eq(kind, label)}}
    case _:
      type_error("node", base)

def count_star_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_integer{count}:
      R.eval_ok{A.cypher_integer{count}}
    case _:
      type_error("integer row count", value)

def predicate_results_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_list{values}:
      all_values(values)
    case _:
      type_error("list of predicate results", value)

def slice_bound_is_null(+bound: CypherSliceBound) -> Bool:
  match bound:
    case slice_bound_null{}:
      True{}
    case _:
      False{}

def slice_bound_clamp(+value: U32, +length: U32) -> U32:
  Bool.pick(U32, U32.is_gt(value, length), length, value)

def slice_bound_normalize(
  +bound: CypherSliceBound,
  +length: U32,
  is_start: Bool
) -> U32:
  match bound:
    case slice_bound_omitted{}:
      Bool.pick(U32, is_start, 0, length)
    case slice_bound_positive{value}:
      slice_bound_clamp(value, length)
    case slice_bound_negative{magnitude}:
      Bool.pick(U32, U32.is_ge(magnitude, length), 0, U32.sub(length, magnitude))
    case slice_bound_null{}:
      0

def finish_slice_step(
  step: CypherSliceBound,
  +base: A.CypherValue,
  +start: CypherSliceBound,
  +stop: CypherSliceBound,
  +length: U32
) -> R.CypherEval<A.CypherValue>:
  match step:
    case slice_bound_omitted{}:
      apply_slice(
        base,
        Some{slice_bound_normalize(start, length, True{})},
        Some{slice_bound_normalize(stop, length, False{})},
        1
      )
    case slice_bound_positive{number}:
      apply_slice(
        base,
        Some{slice_bound_normalize(start, length, True{})},
        Some{slice_bound_normalize(stop, length, False{})},
        number
      )
    case slice_bound_negative{_}:
      R.eval_error{R.runtime_invalid_slice{"negative steps are not supported"}}
    case slice_bound_null{}:
      R.eval_ok{A.cypher_null{}}

def finish_slice_sized(
  +base: A.CypherValue,
  +start: CypherSliceBound,
  +stop: CypherSliceBound,
  +step: CypherSliceBound,
  +length: U32
) -> R.CypherEval<A.CypherValue>:
  finish_slice_step(step, base, start, stop, length)

def finish_slice_bound(
  +base: A.CypherValue,
  +start: CypherSliceBound,
  +stop: CypherSliceBound,
  +step: CypherSliceBound
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    Bool.or(slice_bound_is_null(start), Bool.or(slice_bound_is_null(stop), slice_bound_is_null(step))),
    R.eval_ok{A.cypher_null{}},
    maybe_fold(
      U32,
      R.CypherEval<A.CypherValue>,
      R.size_value(base),
      type_error("list, string, or bytes", base),
      length => finish_slice_sized(base, start, stop, step, length)
    )
  )

def case_when_expr(+branch: A.CypherCaseBranch) -> A.CypherExpr:
  match branch:
    case A.cypher_case_branch{_, when, _}:
      when

def case_then_expr(+branch: A.CypherCaseBranch) -> A.CypherExpr:
  match branch:
    case A.cypher_case_branch{_, _, then}:
      then

def eval_go(
  +fuel: Nat,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +mode: CypherEvalMode
) -> R.CypherEval<A.CypherValue>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match mode:
        case eval_expr_mode{expr}:
          match expr:
            case A.expr_literal{value}:
              R.eval_ok{value}
            case A.expr_variable{name}:
              maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.env_get(name, env), R.eval_error{R.runtime_unbound_variable{name}}, value => R.eval_ok{value})
            case A.expr_parameter{name}:
              maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.env_get(name, params), R.eval_error{R.runtime_missing_parameter{name}}, value => R.eval_ok{value})
            case A.expr_property{base, name}:
              eval_go(next_fuel, db, env, params, eval_property_after{eval_go(next_fuel, db, env, params, eval_expr_mode{base}), name})
            case A.expr_label_test{base, label}:
              eval_go(next_fuel, db, env, params, eval_label_after{eval_go(next_fuel, db, env, params, eval_expr_mode{base}), label})
            case A.expr_index{base, index}:
              eval_go(next_fuel, db, env, params, eval_index_base_after{eval_go(next_fuel, db, env, params, eval_expr_mode{base}), index})
            case A.expr_slice{base, start, stop, step}:
              eval_go(next_fuel, db, env, params, eval_slice_base_after{eval_go(next_fuel, db, env, params, eval_expr_mode{base}), start, stop, step})
            case A.expr_unary{op, arg}:
              eval_go(next_fuel, db, env, params, eval_unary_after{eval_go(next_fuel, db, env, params, eval_expr_mode{arg}), op})
            case A.expr_binary{op, left, right}:
              match op:
                case A.binary_is_null{}:
                  eval_go(next_fuel, db, env, params, eval_is_null_after{eval_go(next_fuel, db, env, params, eval_expr_mode{left}), False{}})
                case A.binary_is_not_null{}:
                  eval_go(next_fuel, db, env, params, eval_is_null_after{eval_go(next_fuel, db, env, params, eval_expr_mode{left}), True{}})
                case _:
                  eval_go(next_fuel, db, env, params, eval_binary_left_after{eval_go(next_fuel, db, env, params, eval_expr_mode{left}), op, right})
            case A.expr_function{name, args, distinct}:
              eval_go(next_fuel, db, env, params, eval_args_items{name, distinct, args, Nil{}})
            case A.expr_case{input, branches, fallback}:
              match input:
                case Some{input_expr}:
                  eval_go(next_fuel, db, env, params, eval_case_input_after{eval_go(next_fuel, db, env, params, eval_expr_mode{input_expr}), branches, fallback})
                case None{}:
                  eval_go(next_fuel, db, env, params, eval_case_branches{None{}, branches, fallback})
            case A.expr_list{items}:
              eval_go(next_fuel, db, env, params, eval_list_items{items, Nil{}})
            case A.expr_map{items}:
              eval_go(next_fuel, db, env, params, eval_map_items{items, Nil{}})
            case A.expr_list_comprehension{variable, list, where_expr, projection}:
              eval_go(next_fuel, db, env, params, eval_comprehension_list_after{eval_go(next_fuel, db, env, params, eval_expr_mode{list}), variable, where_expr, projection})
            case A.expr_pattern{_}:
              R.eval_error{R.runtime_unsupported_pattern{}}
            case A.expr_quantifier{kind, variable, list, where_expr}:
              eval_go(
                next_fuel,
                db,
                env,
                params,
                eval_expr_mode{A.expr_function{
                  quantifier_function_name(kind),
                  [A.expr_list_comprehension{variable, list, None{}, where_expr}],
                  False{},
                }}
              )
            case A.expr_exists{_}:
              R.eval_error{R.runtime_unsupported_pattern{}}
            # evaluated in QueryEval (PatternExprEval.eval_expression with its hook)
            case A.expr_exists_subquery{_}:
              R.eval_error{R.runtime_unsupported_pattern{}}
            case A.expr_pattern_comprehension{_, _, _, _}:
              R.eval_error{R.runtime_unsupported_pattern{}}
            case A.expr_count_star{}:
              maybe_fold(
                A.CypherValue,
                R.CypherEval<A.CypherValue>,
                R.env_get(count_star_name(), env),
                R.eval_error{R.runtime_unbound_variable{count_star_name()}},
                value => count_star_value(value)
              )
            case A.expr_star{}:
              R.eval_error{R.runtime_star_projection{}}
            case A.expr_all{}:
              maybe_fold(
                A.CypherValue,
                R.CypherEval<A.CypherValue>,
                R.env_get(predicate_results_name(), env),
                R.eval_error{R.runtime_unbound_variable{predicate_results_name()}},
                value => predicate_results_value(value)
              )

        case eval_unary_after{result, op}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              apply_unary(op, value)

        case eval_is_null_after{result, negate}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              match negate:
                case True{}:
                  R.eval_ok{A.cypher_bool{Bool.not(is_null(value))}}
                case False{}:
                  R.eval_ok{A.cypher_bool{is_null(value)}}

        case eval_binary_left_after{result, op, right}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{A.cypher_bool{True{}}}:
              match op:
                case A.binary_or{}:
                  R.eval_ok{A.cypher_bool{True{}}}
                case _:
                  eval_go(next_fuel, db, env, params, eval_binary_after{R.eval_ok{A.cypher_bool{True{}}}, op, right})
            case R.eval_ok{A.cypher_bool{False{}}}:
              match op:
                case A.binary_and{}:
                  R.eval_ok{A.cypher_bool{False{}}}
                case _:
                  eval_go(next_fuel, db, env, params, eval_binary_after{R.eval_ok{A.cypher_bool{False{}}}, op, right})
            case R.eval_ok{value}:
              eval_go(next_fuel, db, env, params, eval_binary_after{result, op, right})

        case eval_binary_after{result, op, right}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{left}:
              eval_go(next_fuel, db, env, params, eval_binary_apply_after{eval_go(next_fuel, db, env, params, eval_expr_mode{right}), op, left})

        case eval_binary_apply_after{result, op, left}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{right}:
              apply_binary(op, left, right)

        case eval_property_after{result, name}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              property_value(value, name)

        case eval_label_after{result, label}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              apply_label_test(value, label)

        case eval_index_base_after{result, index}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{base}:
              eval_go(next_fuel, db, env, params, eval_index_after{eval_go(next_fuel, db, env, params, eval_expr_mode{index}), base})

        case eval_index_after{result, base}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{index}:
              apply_index(index, base)

        case eval_slice_base_after{result, start, stop, step}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{base}:
              eval_go(next_fuel, db, env, params, eval_slice_stage{base, start, stop, step, 0, slice_bound_omitted{}, slice_bound_omitted{}, slice_bound_omitted{}})

        case eval_slice_stage{base, start, stop, step, stage, start_value, stop_value, step_value}:
          match stage:
            case 0:
              maybe_fold(
                A.CypherExpr,
                R.CypherEval<A.CypherValue>,
                start,
                eval_go(next_fuel, db, env, params, eval_slice_stage{base, start, stop, step, 1, start_value, stop_value, step_value}),
                start_expr => eval_go(next_fuel, db, env, params, eval_slice_after{eval_go(next_fuel, db, env, params, eval_expr_mode{start_expr}), base, start, stop, step, 1, start_value, stop_value, step_value})
              )
            case 1:
              maybe_fold(
                A.CypherExpr,
                R.CypherEval<A.CypherValue>,
                stop,
                eval_go(next_fuel, db, env, params, eval_slice_stage{base, start, stop, step, 2, start_value, stop_value, step_value}),
                stop_expr => eval_go(next_fuel, db, env, params, eval_slice_after{eval_go(next_fuel, db, env, params, eval_expr_mode{stop_expr}), base, start, stop, step, 2, start_value, stop_value, step_value})
              )
            case 2:
              maybe_fold(
                A.CypherExpr,
                R.CypherEval<A.CypherValue>,
                step,
                eval_go(next_fuel, db, env, params, eval_slice_stage{base, start, stop, step, 3, start_value, stop_value, step_value}),
                step_expr => eval_go(next_fuel, db, env, params, eval_slice_after{eval_go(next_fuel, db, env, params, eval_expr_mode{step_expr}), base, start, stop, step, 3, start_value, stop_value, step_value})
              )
            case 3:
              finish_slice_bound(base, start_value, stop_value, step_value)
            case _:
              R.eval_error{R.runtime_invalid_slice{"invalid slice stage"}}

        case eval_slice_after{result, base, start, stop, step, stage, start_value, stop_value, step_value}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              eval_fold(
                CypherSliceBound,
                R.CypherEval<A.CypherValue>,
                slice_bound(value),
                error => R.eval_error{error},
                +bound => Bool.pick(
                  R.CypherEval<A.CypherValue>,
                  U32.is_eq(stage, 1),
                  eval_go(next_fuel, db, env, params, eval_slice_stage{base, start, stop, step, 1, bound, stop_value, step_value}),
                  Bool.pick(
                    R.CypherEval<A.CypherValue>,
                    U32.is_eq(stage, 2),
                    eval_go(next_fuel, db, env, params, eval_slice_stage{base, start, stop, step, 2, start_value, bound, step_value}),
                    Bool.pick(
                      R.CypherEval<A.CypherValue>,
                      U32.is_eq(stage, 3),
                      finish_slice_bound(base, start_value, stop_value, bound),
                      R.eval_error{R.runtime_invalid_slice{"invalid slice stage"}}
                    )
                  )
                )
              )

        case eval_list_items{items, acc}:
          match items:
            case Nil{}:
              R.eval_ok{A.cypher_list{List.reverse(&2, A.CypherValue, acc)}}
            case item <> rest:
              eval_go(next_fuel, db, env, params, eval_list_item_after{eval_go(next_fuel, db, env, params, eval_expr_mode{item}), rest, acc})

        case eval_list_item_after{result, items, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              eval_go(next_fuel, db, env, params, eval_list_items{items, value <> acc})

        case eval_map_items{items, acc}:
          match items:
            case Nil{}:
              R.eval_ok{A.cypher_map{List.reverse(&2, A.CypherMapEntry, acc)}}
            case A.cypher_map_entry_expr{key, value} <> rest:
              eval_go(next_fuel, db, env, params, eval_map_item_after{eval_go(next_fuel, db, env, params, eval_expr_mode{value}), key, rest, acc})

        case eval_map_item_after{result, key, items, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              eval_go(next_fuel, db, env, params, eval_map_items{items, A.cypher_map_entry{key, value} <> acc})

        case eval_args_items{name, distinct, items, acc}:
          match items:
            case Nil{}:
              eval_go(next_fuel, db, env, params, eval_function_after{R.eval_ok{List.reverse(&2, A.CypherValue, acc)}, name, distinct})
            case item <> rest:
              eval_go(next_fuel, db, env, params, eval_args_item_after{eval_go(next_fuel, db, env, params, eval_expr_mode{item}), name, distinct, rest, acc})

        case eval_args_item_after{result, name, distinct, items, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              eval_go(next_fuel, db, env, params, eval_args_items{name, distinct, items, value <> acc})

        case eval_function_after{result, +name, distinct}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{+args}:
              Bool.pick(
                R.CypherEval<A.CypherValue>,
                is_rand_call(name, args),
                R.eval_ok{A.cypher_float{rand_float(rand_hash(env, 0))}},
                apply_function(name, distinct, args, db)
              )

        case eval_case_input_after{result, branches, fallback}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              eval_go(next_fuel, db, env, params, eval_case_branches{Some{value}, branches, fallback})

        case eval_case_branches{input, branches, fallback}:
          match branches:
            case Nil{}:
              match fallback:
                case Some{fallback_expr}:
                  eval_go(next_fuel, db, env, params, eval_expr_mode{fallback_expr})
                case None{}:
                  R.eval_ok{A.cypher_null{}}
            case branch <> rest:
              eval_go(next_fuel, db, env, params, eval_case_when_after{eval_go(next_fuel, db, env, params, eval_expr_mode{case_when_expr(branch)}), input, branch, rest, fallback})

        case eval_case_when_after{result, input, branch, branches, fallback}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{when}:
              eval_fold(
                Bool,
                R.CypherEval<A.CypherValue>,
                case_matches(input, when),
                error => R.eval_error{error},
                matches => Bool.pick(
                  R.CypherEval<A.CypherValue>,
                  matches,
                  eval_go(next_fuel, db, env, params, eval_expr_mode{case_then_expr(branch)}),
                  eval_go(next_fuel, db, env, params, eval_case_branches{input, branches, fallback})
                )
              )

        case eval_comprehension_list_after{result, variable, where_expr, projection}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{A.cypher_list{items}}:
              eval_go(next_fuel, db, env, params, eval_comprehension_items{variable, items, where_expr, projection, Nil{}})
            case R.eval_ok{value}:
              type_error("list", value)

        case eval_comprehension_items{variable, items, where_expr, projection, acc}:
          match items:
            case Nil{}:
              R.eval_ok{A.cypher_list{List.reverse(&2, A.CypherValue, acc)}}
            case item <> rest:
              +next_env = R.env_set(variable, item, env)
              maybe_fold(
                A.CypherExpr,
                R.CypherEval<A.CypherValue>,
                where_expr,
                eval_go(next_fuel, db, next_env, params, eval_comprehension_projection_after{eval_go(next_fuel, db, next_env, params, eval_expr_mode{projection}), variable, rest, where_expr, projection, acc}),
                where_expression => eval_go(next_fuel, db, next_env, params, eval_comprehension_where_after{eval_go(next_fuel, db, next_env, params, eval_expr_mode{where_expression}), variable, item, rest, where_expr, projection, acc})
              )

        case eval_comprehension_where_after{result, variable, item, items, where_expr, projection, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{A.cypher_bool{True{}}}:
              +next_env = R.env_set(variable, item, env)
              eval_go(next_fuel, db, next_env, params, eval_comprehension_projection_after{eval_go(next_fuel, db, next_env, params, eval_expr_mode{projection}), variable, items, where_expr, projection, acc})
            case R.eval_ok{A.cypher_bool{False{}}}:
              eval_go(next_fuel, db, env, params, eval_comprehension_items{variable, items, where_expr, projection, acc})
            case R.eval_ok{A.cypher_null{}}:
              eval_go(next_fuel, db, env, params, eval_comprehension_items{variable, items, where_expr, projection, acc})
            case R.eval_ok{value}:
              R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

        case eval_comprehension_projection_after{result, variable, items, where_expr, projection, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              eval_go(next_fuel, db, env, params, eval_comprehension_items{variable, items, where_expr, projection, value <> acc})

# --- Public evaluation entry points -----------------------------------------

def eval(
  expr: A.CypherExpr,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  eval_go(fuel, db, env, params, eval_expr_mode{expr})

def eval_default(
  expr: A.CypherExpr,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  eval(expr, db, env, params, default_fuel())

def error_is_unbound(error: R.CypherRuntimeError) -> Bool:
  match error:
    case R.runtime_unbound_variable{_}:
      True{}
    case _:
      False{}

# Empty: no bindings, or the marker row a global aggregation over zero rows
# runs on (ProjectionEval.no_rows_marker).
def env_is_empty(env: List<&2, R.CypherBinding>) -> Bool:
  match env:
    case Nil{}:
      True{}
    case [R.cypher_binding{name, _}]:
      String.eq(name, " no input rows")
    case _:
      False{}

def eval_rows_go(
  +fuel: Nat,
  +expr: A.CypherExpr,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
        case env <> rest:
          eval_fold(
            A.CypherValue,
            R.CypherEval<List<&2, A.CypherValue>>,
            eval_go(next_fuel, db, env, params, eval_expr_mode{expr}),
            +error =>
              Bool.pick(
                R.CypherEval<List<&2, A.CypherValue>>,
                Bool.and(env_is_empty(env), error_is_unbound(error)),
                eval_rows_go(next_fuel, expr, rest, db, params, acc),
                R.eval_error{error}
              ),
            value => eval_rows_go(next_fuel, expr, rest, db, params, value <> acc)
          )

def eval_rows(
  expr: A.CypherExpr,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<List<&2, A.CypherValue>>:
  eval_rows_go(fuel, expr, rows, db, params, Nil{})

def eval_percentile_rows(
  +name: String,
  +distinct: Bool,
  +argument: Maybe<&2, A.CypherExpr>,
  +percentile: FL.F64,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match argument:
    case None{}:
      arity_error(name, 2, 0)
    case Some{expr}:
      eval_fold(
        List<&2, A.CypherValue>,
        R.CypherEval<A.CypherValue>,
        eval_rows(expr, source_rows, db, params, fuel),
        error => R.eval_error{error},
        values => eval_percentile_values(name, distinct, values, percentile)
      )

def eval_percentile(
  +name: String,
  +distinct: Bool,
  +argument: Maybe<&2, A.CypherExpr>,
  +percentile_value: A.CypherValue,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match percentile_value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      +normalized = String.to_lower(name)
      maybe_fold(
        FL.F64,
        R.CypherEval<A.CypherValue>,
        number_as_float(percentile_value),
        argument_error(name, "percentile must be numeric"),
        +percentile => Bool.pick(
          R.CypherEval<A.CypherValue>,
          Bool.and(FL.ge(percentile, FL.F64{0, 0}), Bool.not(FL.gt(percentile, FL.F64{1072693248, 0}))),
          eval_percentile_rows(normalized, distinct, argument, percentile, source_rows, db, params, fuel),
          argument_error(name, "percentile must be between zero and one")
        )
      )

def aggregate_rows(
  +normalized: String,
  +name: String,
  +distinct: Bool,
  +argument: Maybe<&2, A.CypherExpr>,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match argument:
    case None{}:
      Bool.pick(R.CypherEval<A.CypherValue>, String.eq(normalized, "count"), R.eval_ok{A.cypher_integer{R.runtime_list_length(List<&2, R.CypherBinding>, rows)}}, R.eval_error{R.runtime_function_arity{name, 1, 0}})
    case Some{expr}:
      eval_fold(
        List<&2, A.CypherValue>,
        R.CypherEval<A.CypherValue>,
        eval_rows(expr, rows, db, params, fuel),
        error => R.eval_error{error},
        values => aggregate_values(normalized, distinct, values)
      )

def eval_aggregate(
  +name: String,
  distinct: Bool,
  argument: Maybe<&2, A.CypherExpr>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  +normalized = String.to_lower(name)
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    Bool.not(is_aggregate(normalized)),
    R.eval_error{R.runtime_invalid_aggregate{name}},
    aggregate_rows(normalized, name, distinct, argument, rows, db, params, fuel)
  )

# --- Evaluation laws ---------------------------------------------------------

# The laws below are intentionally concrete and closed: they exercise the full
# AST state machine while keeping proof search small and deterministic.

def lit(+value: A.CypherValue) -> A.CypherExpr:
  A.expr_literal{value}

def integer(+number: U32) -> A.CypherValue:
  A.cypher_integer{number}

def int_expr(+number: U32) -> A.CypherExpr:
  lit(integer(number))

def binary(+op: A.CypherBinaryOp, +left: A.CypherExpr, +right: A.CypherExpr) -> A.CypherExpr:
  A.expr_binary{op, left, right}

def call(+name: String, +args: List<&2, A.CypherExpr>) -> A.CypherExpr:
  A.expr_function{name, args, False{}}

def check(+expr: A.CypherExpr) -> R.CypherEval<A.CypherValue>:
  eval_default(expr, R.empty_database(), Nil{}, Nil{})

def sample_runtime_node() -> A.CypherNodeValue:
  A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}

def sample_runtime_relationship() -> A.CypherRelationshipValue:
  A.cypher_relationship_value{"r", "KNOWS", "a", "b", Nil{}}

def graph_database() -> R.CypherDatabase:
  R.cypher_database{[sample_runtime_node(), A.cypher_node_value{"b", ["Person"], Nil{}}], [sample_runtime_relationship()]}

def sample_runtime_path() -> A.CypherValue:
  A.cypher_path{[
    A.cypher_node{sample_runtime_node()},
    A.cypher_relationship{sample_runtime_relationship()},
    A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}},
  ]}

law eval_literal_and_binding:
  {check(int_expr(7)) == R.eval_ok{integer(7)} : R.CypherEval<A.CypherValue>}

def eval_literal_and_binding():
  {==}

law eval_parameter:
  {eval_default(A.expr_parameter{"p"}, R.empty_database(), Nil{}, [R.binding("p", integer(9))]) == R.eval_ok{integer(9)} : R.CypherEval<A.CypherValue>}

def eval_parameter():
  {==}

law arithmetic_precedence_mul_before_add:
  {check(binary(A.binary_add{}, int_expr(2), binary(A.binary_mul{}, int_expr(3), int_expr(4)))) == R.eval_ok{integer(14)} : R.CypherEval<A.CypherValue>}

def arithmetic_precedence_mul_before_add():
  {==}

law arithmetic_precedence_pow_before_mul:
  {check(binary(A.binary_mul{}, int_expr(2), binary(A.binary_pow{}, int_expr(3), int_expr(2)))) == R.eval_ok{A.cypher_float{FL.F64{1077018624, 0}}} : R.CypherEval<A.CypherValue>}

def arithmetic_precedence_pow_before_mul():
  {==}

law arithmetic_parentheses_change_ast:
  {check(binary(A.binary_mul{}, binary(A.binary_add{}, int_expr(2), int_expr(3)), int_expr(4))) == R.eval_ok{integer(20)} : R.CypherEval<A.CypherValue>}

def arithmetic_parentheses_change_ast():
  {==}

law integer_division_truncates:
  {check(binary(A.binary_div{}, int_expr(7), int_expr(2))) == R.eval_ok{integer(3)} : R.CypherEval<A.CypherValue>}

def integer_division_truncates():
  {==}

law integer_modulo:
  {check(binary(A.binary_mod{}, int_expr(7), int_expr(4))) == R.eval_ok{integer(3)} : R.CypherEval<A.CypherValue>}

def integer_modulo():
  {==}

law mixed_numeric_add:
  {check(binary(A.binary_add{}, int_expr(2), lit(A.cypher_float{FL.F64{1071644672, 0}}))) == R.eval_ok{A.cypher_float{FL.add(FL.from_u32(2), FL.F64{1071644672, 0})}} : R.CypherEval<A.CypherValue>}

def mixed_numeric_add():
  {==}

law string_and_list_concatenation:
  {check(binary(A.binary_add{}, lit(A.cypher_string{"a"}), lit(A.cypher_string{"b"}))) == R.eval_ok{A.cypher_string{"ab"}} : R.CypherEval<A.CypherValue>}

def string_and_list_concatenation():
  {==}

law division_by_zero_is_error:
  {check(binary(A.binary_div{}, int_expr(1), int_expr(0))) == R.eval_error{R.runtime_division_by_zero{}} : R.CypherEval<A.CypherValue>}

def division_by_zero_is_error():
  {==}

law percentile_disc_selects_index:
  {percentile_disc_at(
    [A.cypher_float{FL.F64{1076101120, 0}}, A.cypher_float{FL.F64{1077149696, 0}}],
    1
  ) == R.eval_ok{A.cypher_float{FL.F64{1077149696, 0}}} : R.CypherEval<A.CypherValue>}

def percentile_disc_selects_index():
  {==}

law percentile_cont_interpolates_sorted_values:
  {percentile_cont_values(
    Some{A.cypher_float{FL.F64{1076101120, 0}}},
    Some{A.cypher_float{FL.F64{1077149696, 0}}},
    FL.F64{1076101120, 0},
    FL.F64{1076756480, 0}
  ) == R.eval_ok{A.cypher_float{
    FL.add(
      FL.F64{1076101120, 0},
      FL.mul(FL.sub(FL.F64{1076756480, 0}, FL.F64{1076101120, 0}), FL.sub(FL.F64{1077149696, 0}, FL.F64{1076101120, 0}))
    )
  }} : R.CypherEval<A.CypherValue>}

def percentile_cont_interpolates_sorted_values():
  {==}

law small_integer_arithmetic_promotes:
  {[
    add_values(A.cypher_integer{4294967295}, A.cypher_integer{1}),
    mul_values(A.cypher_integer{4294967295}, A.cypher_integer{2}),
  ] == [
    R.eval_ok{A.cypher_wide_integer{False{}, 1, 0}},
    R.eval_ok{A.cypher_wide_integer{False{}, 1, 4294967294}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def small_integer_arithmetic_promotes():
  {==}

law integer_overflow_is_error:
  {check(binary(A.binary_add{}, lit(A.cypher_wide_integer{False{}, 2147483647, 4294967295}), int_expr(1))) == R.eval_error{R.runtime_integer_overflow{}} : R.CypherEval<A.CypherValue>}

def integer_overflow_is_error():
  {==}

law null_arithmetic_propagates:
  {check(binary(A.binary_add{}, lit(A.cypher_null{}), int_expr(1))) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_arithmetic_propagates():
  {==}

law null_equality_is_unknown:
  {check(binary(A.binary_eq{}, lit(A.cypher_null{}), lit(A.cypher_null{}))) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_equality_is_unknown():
  {==}

law null_inequality_is_unknown:
  {check(binary(A.binary_neq{}, int_expr(1), lit(A.cypher_null{}))) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_inequality_is_unknown():
  {==}

law true_or_null_is_true:
  {check(binary(A.binary_or{}, lit(A.cypher_bool{True{}}), lit(A.cypher_null{}))) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def true_or_null_is_true():
  {==}

law false_and_null_is_false:
  {check(binary(A.binary_and{}, lit(A.cypher_bool{False{}}), lit(A.cypher_null{}))) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def false_and_null_is_false():
  {==}

law null_and_true_is_null:
  {check(binary(A.binary_and{}, lit(A.cypher_null{}), lit(A.cypher_bool{True{}}))) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_and_true_is_null():
  {==}

law null_or_false_is_null:
  {check(binary(A.binary_or{}, lit(A.cypher_null{}), lit(A.cypher_bool{False{}}))) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_or_false_is_null():
  {==}

law short_circuit_and_skips_error:
  {check(binary(A.binary_and{}, lit(A.cypher_bool{False{}}), A.expr_variable{"missing"})) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def short_circuit_and_skips_error():
  {==}

law unary_not_null:
  {check(A.expr_unary{A.unary_not{}, lit(A.cypher_null{})}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def unary_not_null():
  {==}

law null_predicates:
  {check(binary(A.binary_is_null{}, lit(A.cypher_null{}), int_expr(0))) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def null_predicates():
  {==}

law not_null_predicate:
  {check(binary(A.binary_is_not_null{}, int_expr(1), int_expr(0))) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def not_null_predicate():
  {==}

law list_and_map_literals:
  {check(A.expr_map{[A.cypher_map_entry_expr{"x", int_expr(1)}]}) == R.eval_ok{A.cypher_map{[A.cypher_map_entry{"x", integer(1)}]}} : R.CypherEval<A.CypherValue>}

def list_and_map_literals():
  {==}

law property_and_index:
  {check(A.expr_property{A.expr_map{[A.cypher_map_entry_expr{"xs", A.expr_list{[int_expr(4), int_expr(5)]}}]}, "xs"}) == R.eval_ok{A.cypher_list{[integer(4), integer(5)]}} : R.CypherEval<A.CypherValue>}

def property_and_index():
  {==}

law out_of_range_index_is_null:
  {check(A.expr_index{A.expr_list{[int_expr(4)]}, int_expr(2)}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def out_of_range_index_is_null():
  {==}

law slice_evaluates_bounds:
  {check(A.expr_slice{A.expr_list{[int_expr(0), int_expr(1), int_expr(2), int_expr(3), int_expr(4)]}, Some{int_expr(1)}, Some{int_expr(5)}, Some{int_expr(2)}}) == R.eval_ok{A.cypher_list{[integer(1), integer(3)]}} : R.CypherEval<A.CypherValue>}

def slice_evaluates_bounds():
  {==}

law negative_slice_bounds:
  {[
    check(A.expr_slice{A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}, Some{lit(A.cypher_negative_integer{3})}, Some{lit(A.cypher_negative_integer{1})}, None{}}),
    check(A.expr_slice{A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}, Some{lit(A.cypher_negative_integer{5})}, Some{int_expr(5)}, None{}}),
  ] == [
    R.eval_ok{A.cypher_list{[integer(1), integer(2)]}},
    R.eval_ok{A.cypher_list{[integer(1), integer(2), integer(3)]}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def negative_slice_bounds():
  {==}

law null_slice_bound_is_null:
  {[
    check(A.expr_slice{A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}, Some{lit(A.cypher_null{})}, Some{int_expr(3)}, None{}}),
    check(A.expr_slice{A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}, None{}, Some{lit(A.cypher_null{})}, None{}}),
  ] == [
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_null{}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def null_slice_bound_is_null():
  {==}

law zero_slice_step_is_error:
  {check(A.expr_slice{A.expr_list{[int_expr(1)]}, None{}, None{}, Some{int_expr(0)}}) == R.eval_error{R.runtime_invalid_slice{"step must not be zero"}} : R.CypherEval<A.CypherValue>}

def zero_slice_step_is_error():
  {==}

law list_comprehension_filters:
  {check(A.expr_list_comprehension{"x", A.expr_list{[int_expr(1), int_expr(2), int_expr(3), int_expr(4)]}, Some{binary(A.binary_gt{}, A.expr_variable{"x"}, int_expr(2))}, binary(A.binary_mul{}, A.expr_variable{"x"}, int_expr(10))}) == R.eval_ok{A.cypher_list{[integer(30), integer(40)]}} : R.CypherEval<A.CypherValue>}

def list_comprehension_filters():
  {==}

law searched_case:
  {check(A.expr_case{None{}, [A.cypher_case_branch{None{}, lit(A.cypher_bool{False{}}), int_expr(1)}, A.cypher_case_branch{None{}, lit(A.cypher_bool{True{}}), int_expr(2)}], Some{int_expr(3)}}) == R.eval_ok{integer(2)} : R.CypherEval<A.CypherValue>}

def searched_case():
  {==}

law simple_case:
  {check(A.expr_case{Some{int_expr(2)}, [A.cypher_case_branch{Some{int_expr(2)}, int_expr(2), int_expr(10)}, A.cypher_case_branch{Some{int_expr(2)}, int_expr(3), int_expr(30)}], Some{int_expr(0)}}) == R.eval_ok{integer(10)} : R.CypherEval<A.CypherValue>}

def simple_case():
  {==}

law list_functions:
  {check(call("head", [A.expr_list{[int_expr(1), int_expr(2)]}])) == R.eval_ok{integer(1)} : R.CypherEval<A.CypherValue>}

def list_functions():
  {==}

law size_last_tail:
  {check(call("size", [A.expr_list{[int_expr(1), int_expr(2)]}])) == R.eval_ok{integer(2)} : R.CypherEval<A.CypherValue>}

def size_last_tail():
  {==}

law keys_function:
  {check(call("keys", [A.expr_map{[A.cypher_map_entry_expr{"a", int_expr(1)}, A.cypher_map_entry_expr{"b", int_expr(2)}]}])) == R.eval_ok{A.cypher_list{[A.cypher_string{"a"}, A.cypher_string{"b"}]}} : R.CypherEval<A.CypherValue>}

def keys_function():
  {==}

law integer_to_float_conversion:
  {check(call("toFloat", [int_expr(3)])) == R.eval_ok{A.cypher_float{FL.from_u32(3)}} : R.CypherEval<A.CypherValue>}

def integer_to_float_conversion():
  {==}

law float_string_parser_is_deterministic:
  {parse_float_text("-1.25") == FL.read("-1.25") : Maybe<&2, FL.F64>}

def float_string_parser_is_deterministic():
  {==}

law string_conversion:
  {check(call("toString", [int_expr(42)])) == R.eval_ok{A.cypher_string{"42"}} : R.CypherEval<A.CypherValue>}

def string_conversion():
  {==}

law coalesce_skips_null:
  {check(call("coalesce", [lit(A.cypher_null{}), int_expr(8)])) == R.eval_ok{integer(8)} : R.CypherEval<A.CypherValue>}

def coalesce_skips_null():
  {==}

law deterministic_temporal_constructor:
  {check(call("date", Nil{})) == R.eval_ok{A.cypher_date{"1970-01-01"}} : R.CypherEval<A.CypherValue>}

def deterministic_temporal_constructor():
  {==}

law temporal_call_constructors:
  {[
    check(call("localtime", [lit(A.cypher_string{"12:31:14.123456789"})])),
    check(call("duration", [lit(A.cypher_string{"P14DT16H12M70.000000001S"})])),
  ] == [
    R.eval_ok{A.cypher_local_time{"12:31:14.123456789"}},
    R.eval_ok{A.cypher_duration{"P14DT16H13M10.000000001S"}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def temporal_call_constructors():
  {==}

law all_predicate_results:
  {check(call("all", [A.expr_list{[lit(A.cypher_bool{True{}}), lit(A.cypher_bool{True{}})]}])) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def all_predicate_results():
  {==}

law all_null_predicate_result:
  {check(call("all", [A.expr_list{[lit(A.cypher_bool{True{}}), lit(A.cypher_null{})]}])) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def all_null_predicate_result():
  {==}

law distinct_collect:
  {check(A.expr_function{"collect", [A.expr_list{[int_expr(1), int_expr(1), int_expr(2)]}], True{}}) == R.eval_ok{A.cypher_list{[integer(1), integer(2)]}} : R.CypherEval<A.CypherValue>}

def distinct_collect():
  {==}

law aggregate_count_sum_avg:
  {aggregate_values("count", False{}, [integer(1), integer(2), A.cypher_null{}]) == R.eval_ok{integer(2)} : R.CypherEval<A.CypherValue>}

def aggregate_count_sum_avg():
  {==}

law aggregate_min_max:
  {aggregate_values("min", False{}, [integer(3), integer(1), integer(2)]) == R.eval_ok{integer(1)} : R.CypherEval<A.CypherValue>}

def aggregate_min_max():
  {==}

law aggregate_over_rows:
  {eval_aggregate("sum", False{}, Some{A.expr_property{A.expr_variable{"row"}, "x"}}, [[R.binding("row", A.cypher_map{[A.cypher_map_entry{"x", integer(2)}]})], [R.binding("row", A.cypher_map{[A.cypher_map_entry{"x", integer(3)}]})]], R.empty_database(), Nil{}, 128n) == R.eval_ok{integer(5)} : R.CypherEval<A.CypherValue>}

def aggregate_over_rows():
  {==}

law count_star_uses_supplied_environment:
  {eval_default(A.expr_count_star{}, R.empty_database(), [R.binding(count_star_name(), integer(4))], Nil{}) == R.eval_ok{integer(4)} : R.CypherEval<A.CypherValue>}

def count_star_uses_supplied_environment():
  {==}

law label_predicate_tests_node:
  {[
    eval_default(
      A.expr_label_test{A.expr_variable{"n"}, "Person"},
      graph_database(),
      [R.binding("n", A.cypher_node{sample_runtime_node()})],
      Nil{}
    ),
    eval_default(
      A.expr_label_test{A.expr_variable{"n"}, "Missing"},
      graph_database(),
      [R.binding("n", A.cypher_node{sample_runtime_node()})],
      Nil{}
    ),
  ] == [
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_bool{False{}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def label_predicate_tests_node():
  {==}

law star_outside_projection_is_error:
  {eval_default(
    A.expr_star{},
    graph_database(),
    Nil{},
    Nil{}
  ) == R.eval_error{R.runtime_star_projection{}} : R.CypherEval<A.CypherValue>}

def star_outside_projection_is_error():
  {==}

law graph_property_and_identity:
  {eval_default(A.expr_property{A.expr_variable{"n"}, "name"}, graph_database(), [R.binding("n", A.cypher_node{sample_runtime_node()})], Nil{}) == R.eval_ok{A.cypher_string{"Ada"}} : R.CypherEval<A.CypherValue>}

def graph_property_and_identity():
  {==}

law start_and_end_node:
  {eval_default(call("startNode", [A.expr_variable{"r"}]), graph_database(), [R.binding("r", A.cypher_relationship{sample_runtime_relationship()})], Nil{}) == R.eval_ok{A.cypher_node{sample_runtime_node()}} : R.CypherEval<A.CypherValue>}

def start_and_end_node():
  {==}

law graph_labels_type_properties:
  {eval_default(call("labels", [A.expr_variable{"n"}]), graph_database(), [R.binding("n", A.cypher_node{sample_runtime_node()})], Nil{}) == R.eval_ok{A.cypher_list{[A.cypher_string{"Person"}]}} : R.CypherEval<A.CypherValue>}

def graph_labels_type_properties():
  {==}

law dangling_endpoint_is_error:
  {eval_default(call("endNode", [A.expr_variable{"r"}]), R.empty_database(), [R.binding("r", A.cypher_relationship{A.cypher_relationship_value{"r", "KNOWS", "a", "missing", Nil{}}})], Nil{}) == R.eval_error{R.runtime_missing_graph_entity{"node", "missing"}} : R.CypherEval<A.CypherValue>}

def dangling_endpoint_is_error():
  {==}

law unknown_function_is_error:
  {check(call("doesNotExist", Nil{})) == R.eval_error{R.runtime_unknown_function{"doesNotExist"}} : R.CypherEval<A.CypherValue>}

def unknown_function_is_error():
  {==}

law wrong_arity_is_error:
  {check(call("size", Nil{})) == R.eval_error{R.runtime_function_arity{"size", 1, 0}} : R.CypherEval<A.CypherValue>}

def wrong_arity_is_error():
  {==}

law fuel_exhaustion_is_error:
  {eval(int_expr(1), R.empty_database(), Nil{}, Nil{}, 0n) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<A.CypherValue>}

def fuel_exhaustion_is_error():
  {==}

law missing_variable_is_error:
  {check(A.expr_variable{"missing"}) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<A.CypherValue>}

def missing_variable_is_error():
  {==}

law integer_addition_commutes:
  {check(binary(A.binary_add{}, int_expr(2), int_expr(7))) == check(binary(A.binary_add{}, int_expr(7), int_expr(2))) : R.CypherEval<A.CypherValue>}

def integer_addition_commutes():
  {==}

law integer_addition_associates:
  {check(binary(A.binary_add{}, binary(A.binary_add{}, int_expr(2), int_expr(3)), int_expr(4))) == check(binary(A.binary_add{}, int_expr(2), binary(A.binary_add{}, int_expr(3), int_expr(4)))) : R.CypherEval<A.CypherValue>}

def integer_addition_associates():
  {==}

law integer_multiplication_distributes:
  {check(binary(A.binary_mul{}, int_expr(2), binary(A.binary_add{}, int_expr(3), int_expr(4)))) == check(binary(A.binary_add{}, binary(A.binary_mul{}, int_expr(2), int_expr(3)), binary(A.binary_mul{}, int_expr(2), int_expr(4)))) : R.CypherEval<A.CypherValue>}

def integer_multiplication_distributes():
  {==}

law unary_plus_preserves_integer:
  {check(A.expr_unary{A.unary_plus{}, int_expr(9)}) == R.eval_ok{integer(9)} : R.CypherEval<A.CypherValue>}

def unary_plus_preserves_integer():
  {==}

law unary_minus_float_is_deterministic:
  {check(A.expr_unary{A.unary_minus{}, lit(A.cypher_float{FL.F64{1073217536, 0}})}) == R.eval_ok{A.cypher_float{FL.sub(FL.F64{0, 0}, FL.F64{1073217536, 0})}} : R.CypherEval<A.CypherValue>}

def unary_minus_float_is_deterministic():
  {==}

law comparison_operators:
  {check(binary(A.binary_lt{}, int_expr(2), int_expr(3))) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def comparison_operators():
  {==}

law string_predicates:
  {check(binary(A.binary_starts_with{}, lit(A.cypher_string{"alpha"}), lit(A.cypher_string{"al"}))) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def string_predicates():
  {==}

law list_membership:
  {check(binary(A.binary_in{}, int_expr(2), A.expr_list{[int_expr(1), int_expr(2)]})) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def list_membership():
  {==}

law list_concatenation_preserves_order:
  {check(binary(A.binary_add{}, A.expr_list{[int_expr(1)]}, A.expr_list{[int_expr(2), int_expr(3)]})) == R.eval_ok{A.cypher_list{[integer(1), integer(2), integer(3)]}} : R.CypherEval<A.CypherValue>}

def list_concatenation_preserves_order():
  {==}

law missing_map_property_is_null:
  {check(A.expr_property{A.expr_map{[A.cypher_map_entry_expr{"x", int_expr(1)}]}, "y"}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def missing_map_property_is_null():
  {==}

# Strings are not indexable (openCypher: a TypeError).
law string_index_is_type_error:
  {check(A.expr_index{lit(A.cypher_string{"abc"}), int_expr(1)}) == R.eval_error{R.runtime_type_error{"list, string, or bytes", "string"}} : R.CypherEval<A.CypherValue>}

def string_index_is_type_error():
  {==}

law null_xor_true_is_null:
  {check(binary(A.binary_xor{}, lit(A.cypher_null{}), lit(A.cypher_bool{True{}}))) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_xor_true_is_null():
  {==}

law true_xor_true_is_false:
  {check(binary(A.binary_xor{}, lit(A.cypher_bool{True{}}), lit(A.cypher_bool{True{}}))) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def true_xor_true_is_false():
  {==}

law short_circuit_or_skips_error:
  {check(binary(A.binary_or{}, lit(A.cypher_bool{True{}}), A.expr_variable{"missing"})) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def short_circuit_or_skips_error():
  {==}

law case_fallback:
  {check(A.expr_case{None{}, [A.cypher_case_branch{None{}, lit(A.cypher_bool{False{}}), int_expr(1)}], Some{int_expr(9)}}) == R.eval_ok{integer(9)} : R.CypherEval<A.CypherValue>}

def case_fallback():
  {==}

law comprehension_without_filter:
  {check(A.expr_list_comprehension{"x", A.expr_list{[int_expr(1), int_expr(2)]}, None{}, binary(A.binary_add{}, A.expr_variable{"x"}, int_expr(1))}) == R.eval_ok{A.cypher_list{[integer(2), integer(3)]}} : R.CypherEval<A.CypherValue>}

def comprehension_without_filter():
  {==}

law quantifier_all:
  {check(A.expr_quantifier{A.quantifier_all{}, "x", A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}, binary(A.binary_gt{}, A.expr_variable{"x"}, int_expr(0))}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def quantifier_all():
  {==}

law quantifier_all_preserves_null:
  {check(A.expr_quantifier{A.quantifier_all{}, "x", A.expr_list{[int_expr(1)]}, lit(A.cypher_null{})}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def quantifier_all_preserves_null():
  {==}

law quantifier_any:
  {check(A.expr_quantifier{A.quantifier_any{}, "x", A.expr_list{[int_expr(1), int_expr(2)]}, binary(A.binary_eq{}, A.expr_variable{"x"}, int_expr(2))}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def quantifier_any():
  {==}

# a null predicate result may be true, so none(...) is unknown (the TCK's Quantifier1)
law quantifier_none_null_is_unknown:
  {check(A.expr_quantifier{A.quantifier_none{}, "x", A.expr_list{[int_expr(1), int_expr(2)]}, lit(A.cypher_null{})}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def quantifier_none_null_is_unknown():
  {==}

law quantifier_single_counts_true:
  {[
    check(A.expr_quantifier{A.quantifier_single{}, "x", A.expr_list{[int_expr(1)]}, lit(A.cypher_bool{True{}})}),
    check(A.expr_quantifier{A.quantifier_single{}, "x", A.expr_list{[int_expr(1), int_expr(2)]}, lit(A.cypher_bool{True{}})}),
  ] == [
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_bool{False{}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def quantifier_single_counts_true():
  {==}

law expr_all_uses_supplied_results:
  {eval_default(A.expr_all{}, R.empty_database(), [R.binding(predicate_results_name(), A.cypher_list{[A.cypher_bool{True{}}, A.cypher_bool{False{}}]})], Nil{}) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def expr_all_uses_supplied_results():
  {==}

law last_list_function:
  {check(call("last", [A.expr_list{[int_expr(1), int_expr(2)]}])) == R.eval_ok{integer(2)} : R.CypherEval<A.CypherValue>}

def last_list_function():
  {==}

law tail_list_function:
  {check(call("tail", [A.expr_list{[int_expr(1), int_expr(2)]}])) == R.eval_ok{A.cypher_list{[integer(2)]}} : R.CypherEval<A.CypherValue>}

def tail_list_function():
  {==}

law empty_head_is_null:
  {check(call("head", [A.expr_list{Nil{}}])) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def empty_head_is_null():
  {==}

law boolean_to_string:
  {check(call("toString", [lit(A.cypher_bool{True{}})])) == R.eval_ok{A.cypher_string{"true"}} : R.CypherEval<A.CypherValue>}

def boolean_to_string():
  {==}

law deterministic_timestamp:
  {check(call("timestamp", Nil{})) == R.eval_ok{A.cypher_datetime{"1970-01-01T00:00:00Z"}} : R.CypherEval<A.CypherValue>}

def deterministic_timestamp():
  {==}

law deterministic_time:
  {check(call("time", Nil{})) == R.eval_ok{A.cypher_time{"00:00:00Z"}} : R.CypherEval<A.CypherValue>}

def deterministic_time():
  {==}

law deterministic_datetime:
  {check(call("datetime", Nil{})) == R.eval_ok{A.cypher_datetime{"1970-01-01T00:00:00Z"}} : R.CypherEval<A.CypherValue>}

def deterministic_datetime():
  {==}

law graph_id:
  {eval_default(call("id", [A.expr_variable{"n"}]), graph_database(), [R.binding("n", A.cypher_node{sample_runtime_node()})], Nil{}) == R.eval_ok{A.cypher_string{"a"}} : R.CypherEval<A.CypherValue>}

def graph_id():
  {==}

law graph_relationship_type:
  {eval_default(call("type", [A.expr_variable{"r"}]), graph_database(), [R.binding("r", A.cypher_relationship{sample_runtime_relationship()})], Nil{}) == R.eval_ok{A.cypher_string{"KNOWS"}} : R.CypherEval<A.CypherValue>}

def graph_relationship_type():
  {==}

law graph_properties:
  {eval_default(call("properties", [A.expr_variable{"n"}]), graph_database(), [R.binding("n", A.cypher_node{sample_runtime_node()})], Nil{}) == R.eval_ok{A.cypher_map{[A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}} : R.CypherEval<A.CypherValue>}

def graph_properties():
  {==}

law graph_end_node:
  {eval_default(call("endNode", [A.expr_variable{"r"}]), graph_database(), [R.binding("r", A.cypher_relationship{sample_runtime_relationship()})], Nil{}) == R.eval_ok{A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}} : R.CypherEval<A.CypherValue>}

def graph_end_node():
  {==}

law path_nodes_function:
  {check(call("nodes", [lit(sample_runtime_path())])) == R.eval_ok{A.cypher_list{[A.cypher_node{sample_runtime_node()}, A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}]}} : R.CypherEval<A.CypherValue>}

def path_nodes_function():
  {==}

law path_relationships_function:
  {check(call("relationships", [lit(sample_runtime_path())])) == R.eval_ok{A.cypher_list{[A.cypher_relationship{sample_runtime_relationship()}]}} : R.CypherEval<A.CypherValue>}

def path_relationships_function():
  {==}

law path_length:
  {check(call("length", [lit(sample_runtime_path())])) == R.eval_ok{integer(1)} : R.CypherEval<A.CypherValue>}

def path_length():
  {==}

law aggregate_sum:
  {aggregate_values("sum", False{}, [integer(1), integer(2), integer(3)]) == R.eval_ok{integer(6)} : R.CypherEval<A.CypherValue>}

def aggregate_sum():
  {==}

law aggregate_avg:
  {aggregate_values("avg", False{}, [integer(2), integer(4)]) == R.eval_ok{A.cypher_float{FL.div(FL.add(FL.add(FL.F64{0, 0}, FL.from_u32(2)), FL.from_u32(4)), FL.from_u32(2))}} : R.CypherEval<A.CypherValue>}

def aggregate_avg():
  {==}

law aggregate_max:
  {aggregate_values("max", False{}, [integer(3), integer(1), integer(2)]) == R.eval_ok{integer(3)} : R.CypherEval<A.CypherValue>}

def aggregate_max():
  {==}

law aggregate_collect_preserves_duplicates:
  {aggregate_values("collect", False{}, [integer(1), A.cypher_null{}, integer(1), integer(2)]) == R.eval_ok{A.cypher_list{[integer(1), integer(1), integer(2)]}} : R.CypherEval<A.CypherValue>}

def aggregate_collect_preserves_duplicates():
  {==}

law aggregate_distinct_count:
  {aggregate_values("count", True{}, [integer(1), integer(1), integer(2)]) == R.eval_ok{integer(2)} : R.CypherEval<A.CypherValue>}

def aggregate_distinct_count():
  {==}

law aggregate_empty_sum:
  {aggregate_values("sum", False{}, Nil{}) == R.eval_ok{integer(0)} : R.CypherEval<A.CypherValue>}

def aggregate_empty_sum():
  {==}

law aggregate_count_star_rows:
  {eval_aggregate("count", False{}, None{}, [Nil{}, Nil{}], R.empty_database(), Nil{}, 32n) == R.eval_ok{integer(2)} : R.CypherEval<A.CypherValue>}

def aggregate_count_star_rows():
  {==}

law invalid_aggregate_is_error:
  {eval_aggregate("median", False{}, None{}, Nil{}, R.empty_database(), Nil{}, 32n) == R.eval_error{R.runtime_invalid_aggregate{"median"}} : R.CypherEval<A.CypherValue>}

def invalid_aggregate_is_error():
  {==}

law missing_parameter_is_error:
  {check(A.expr_parameter{"missing"}) == R.eval_error{R.runtime_missing_parameter{"missing"}} : R.CypherEval<A.CypherValue>}

def missing_parameter_is_error():
  {==}

law wrong_index_type_is_error:
  {check(A.expr_index{A.expr_list{[int_expr(1)]}, lit(A.cypher_string{"x"})}) == R.eval_error{R.runtime_type_error{"integer or null", "string"}} : R.CypherEval<A.CypherValue>}

def wrong_index_type_is_error():
  {==}

law non_boolean_all_is_error:
  {check(call("all", [A.expr_list{[int_expr(1)]}])) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<A.CypherValue>}

def non_boolean_all_is_error():
  {==}

law distinct_scalar_function_is_error:
  {check(A.expr_function{"size", [A.expr_list{[int_expr(1)]}], True{}}) == R.eval_error{R.runtime_distinct_non_aggregate{"size"}} : R.CypherEval<A.CypherValue>}

def distinct_scalar_function_is_error():
  {==}

law signed_unary_minus:
  {[
    check(A.expr_unary{A.unary_minus{}, int_expr(42)}),
    check(A.expr_unary{A.unary_minus{}, lit(A.cypher_negative_integer{42})}),
    check(A.expr_unary{A.unary_minus{}, int_expr(0)}),
  ] == [
    R.eval_ok{A.cypher_negative_integer{42}},
    R.eval_ok{integer(42)},
    R.eval_ok{integer(0)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_unary_minus():
  {==}

law signed_arithmetic_crosses_signs:
  {[
    add_values(A.cypher_negative_integer{7}, integer(3)),
    sub_values(integer(3), A.cypher_negative_integer{7}),
    mul_values(A.cypher_negative_integer{3}, integer(4)),
    div_values(A.cypher_negative_integer{7}, integer(2)),
  ] == [
    R.eval_ok{A.cypher_negative_integer{4}},
    R.eval_ok{integer(10)},
    R.eval_ok{A.cypher_negative_integer{12}},
    R.eval_ok{A.cypher_negative_integer{3}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_arithmetic_crosses_signs():
  {==}

law signed_modulo_follows_dividend:
  {[
    mod_values(A.cypher_negative_integer{7}, integer(4)),
    mod_values(integer(7), A.cypher_negative_integer{4}),
    mod_values(A.cypher_negative_integer{7}, A.cypher_negative_integer{4}),
  ] == [
    R.eval_ok{A.cypher_negative_integer{3}},
    R.eval_ok{A.cypher_negative_integer{3}},
    R.eval_ok{integer(3)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_modulo_follows_dividend():
  {==}

law negative_integer_mixed_float_arithmetic:
  {[
    sub_values(A.cypher_negative_integer{2}, A.cypher_float{FL.F64{1071644672, 0}}),
    mul_values(A.cypher_float{FL.F64{1073741824, 0}}, A.cypher_negative_integer{3}),
    div_values(A.cypher_negative_integer{3}, A.cypher_float{FL.F64{1073741824, 0}}),
  ] == [
    R.eval_ok{A.cypher_float{FL.sub(FL.sub(FL.F64{0, 0}, FL.from_u32(2)), FL.F64{1071644672, 0})}},
    R.eval_ok{A.cypher_float{FL.mul(FL.F64{1073741824, 0}, FL.sub(FL.F64{0, 0}, FL.from_u32(3)))}},
    R.eval_ok{A.cypher_float{FL.div(FL.sub(FL.F64{0, 0}, FL.from_u32(3)), FL.F64{1073741824, 0})}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def negative_integer_mixed_float_arithmetic():
  {==}

law signed_aggregates:
  {[
    aggregate_values("sum", False{}, [integer(5), A.cypher_negative_integer{2}, A.cypher_negative_integer{4}]),
    aggregate_values("avg", False{}, [integer(2), A.cypher_negative_integer{4}]),
    aggregate_values("min", False{}, [integer(1), A.cypher_negative_integer{4}]),
  ] == [
    R.eval_ok{A.cypher_negative_integer{1}},
    R.eval_ok{A.cypher_float{FL.div(FL.add(FL.add(FL.F64{0, 0}, FL.from_u32(2)), FL.sub(FL.F64{0, 0}, FL.from_u32(4))), FL.from_u32(2))}},
    R.eval_ok{A.cypher_negative_integer{4}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_aggregates():
  {==}

law signed_numeric_conversions:
  {[
    to_integer_value(A.cypher_string{"-42"}),
    to_float_value(A.cypher_negative_integer{3}),
  ] == [
    R.eval_ok{A.cypher_negative_integer{42}},
    R.eval_ok{A.cypher_float{FL.sub(FL.F64{0, 0}, FL.from_u32(3))}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_numeric_conversions():
  {==}

law negative_index_returns_from_end:
  {[
    check(A.expr_index{A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}, lit(A.cypher_negative_integer{1})}),
    check(A.expr_index{A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}, lit(A.cypher_negative_integer{4})}),
  ] == [
    R.eval_ok{integer(3)},
    R.eval_ok{A.cypher_null{}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def negative_index_returns_from_end():
  {==}

law wide_expression_arithmetic:
  {[
    add_values(A.cypher_wide_integer{False{}, 1, 0}, integer(1)),
    sub_values(A.cypher_wide_integer{True{}, 2147483648, 0}, A.cypher_negative_integer{1}),
    mul_values(A.cypher_wide_integer{False{}, 1, 0}, integer(2)),
    div_values(A.cypher_wide_integer{False{}, 1, 1}, integer(2)),
  ] == [
    R.eval_ok{A.cypher_wide_integer{False{}, 1, 1}},
    R.eval_ok{A.cypher_wide_integer{True{}, 2147483647, 4294967295}},
    R.eval_ok{A.cypher_wide_integer{False{}, 2, 0}},
    R.eval_ok{integer(2147483648)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def wide_expression_arithmetic():
  {==}

law scalar_numeric_functions:
  {[
    check(call("abs", [lit(A.cypher_negative_integer{3})])),
    check(call("sign", [lit(A.cypher_negative_integer{3})])),
  ] == [
    R.eval_ok{integer(3)},
    R.eval_ok{A.cypher_negative_integer{1}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def scalar_numeric_functions():
  {==}

law range_and_reverse_functions:
  {[
    check(call("range", [lit(A.cypher_negative_integer{2}), int_expr(2)])),
    check(call("range", [int_expr(0), int_expr(5), int_expr(2)])),
    check(call("reverse", [A.expr_list{[int_expr(1), int_expr(2), int_expr(3)]}])),
    check(call("reverse", [lit(A.cypher_string{"abc"})])),
  ] == [
    R.eval_ok{A.cypher_list{[A.cypher_negative_integer{2}, A.cypher_negative_integer{1}, integer(0), integer(1), integer(2)]}},
    R.eval_ok{A.cypher_list{[integer(0), integer(2), integer(4)]}},
    R.eval_ok{A.cypher_list{[integer(3), integer(2), integer(1)]}},
    R.eval_ok{A.cypher_string{"cba"}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def range_and_reverse_functions():
  {==}

law boolean_and_string_functions:
  {[
    check(call("toBoolean", [lit(A.cypher_string{" true "})])),
    check(call("toBoolean", [lit(A.cypher_string{"invalid"})])),
    check(call("toLower", [lit(A.cypher_string{"AbC"})])),
    check(call("substring", [lit(A.cypher_string{"0123456789"}), int_expr(1)])),
    check(call("substring", [lit(A.cypher_string{"0123456789"}), int_expr(1), int_expr(3)])),
    check(call("split", [lit(A.cypher_string{"one1two"}), lit(A.cypher_string{"1"})])),
  ] == [
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_string{"abc"}},
    R.eval_ok{A.cypher_string{"123456789"}},
    R.eval_ok{A.cypher_string{"123"}},
    R.eval_ok{A.cypher_list{[A.cypher_string{"one"}, A.cypher_string{"two"}]}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def boolean_and_string_functions():
  {==}

# rand() is a function of the row: an empty row gives 0.25
law deterministic_rand:
  {check(call("rand", Nil{})) == R.eval_ok{A.cypher_float{FL.F64{1070596096, 0}}} : R.CypherEval<A.CypherValue>}

def deterministic_rand():
  {==}

law range_zero_step_is_argument_error:
  {check(call("range", [int_expr(0), int_expr(1), int_expr(0)])) == R.eval_error{R.runtime_argument_error{"range", "step must not be zero"}} : R.CypherEval<A.CypherValue>}

def range_zero_step_is_argument_error():
  {==}

law wide_numeric_conversions:
  {[
    to_integer_value(A.cypher_string{"9223372036854775807"}),
    to_float_value(A.cypher_wide_integer{False{}, 1, 0}),
  ] == [
    R.eval_ok{A.cypher_wide_integer{False{}, 2147483647, 4294967295}},
    R.eval_ok{A.cypher_float{FL.F64{1106247680, 0}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def wide_numeric_conversions():
  {==}
