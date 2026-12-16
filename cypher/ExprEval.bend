import Base
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Integer.bend as I
import ./Temporal.bend as T
import ./Order.bend as O
import ./ExtraFunctions.bend as XF

# Pure, total openCypher expression evaluation.
#
# Public entry points:
#   eval(expr, db, env, params)
#   eval_default(expr, db, env, params)
#   eval_rows(expr, rows, db, params)
#   eval_aggregate(name, distinct, argument, rows, db, params)
#   aggregate_values(name, distinct, values)
#   all_values(values)
#
# Evaluation is one structural recursion on the expression (eval_go), with no
# fuel; there is no mutual recursion, unsafe code, IO, clock access, mutation,
# or partial graph lookup. range() alone counts down a Nat: its values come
# from integer steps, and the count doubles as UNWIND's row cap.

# --- Public conventions ------------------------------------------------------

def count_star_name() -> String:
  "$count"

def predicate_results_name() -> String:
  "$predicates"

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

def arity_error(
  +name: String,
  +expected: U32,
  +actual: U32
) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_function_arity{name, expected, actual}}

def checked_wide(result: Maybe<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, result, R.eval_error{R.runtime_integer_overflow{}}, value => R.eval_ok{value})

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

# a slice bound from an integer: its magnitude, saturated at 2^32 - 1
def slice_bound_of(+n: W.W64) -> CypherSliceBound:
  Bool.pick(CypherSliceBound, W.i64_is_neg(n), slice_bound_negative{W.u32_saturated(W.i64_abs(n))}, slice_bound_positive{W.u32_saturated(n)})

def slice_bound(+value: A.CypherValue) -> R.CypherEval<CypherSliceBound>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{slice_bound_null{}}
    case A.cypher_integer{n}:
      R.eval_ok{slice_bound_of(n)}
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
    case A.cypher_float{_}:
      R.eval_ok{value}
    case _:
      R.type_error("number", value)

def apply_minus_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_integer{_}:
      checked_wide(I.integer_negate(value))
    case A.cypher_float{number}:
      R.eval_ok{A.cypher_float{FL.sub(FL.F64{0, 0}, number)}}
    case _:
      R.type_error("number", value)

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
# The value of left = right: None is null (unknown), Some{b} is b. Lists
# compare element by element and maps key by key: a definite difference (a
# different length, key set or element) is false, otherwise any null inside
# makes the answer null ([null] = [1] is null, [1, null] = [2, null] false).

# three-valued AND: false if either is false, else null if either is null
def ternary_and(a: Maybe<&2, Bool>, b: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match a:
    case Some{x}:
      match x:
        case False{}:
          Some{False{}}
        case True{}:
          b
    case None{}:
      match b:
        case Some{y}:
          match y:
            case False{}:
              Some{False{}}
            case True{}:
              None{}
        case None{}:
          None{}

def eq_same_length(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          True{}
        case y <> yr:
          False{}
    case x <> xr:
      match ys:
        case Nil{}:
          False{}
        case y <> yr:
          eq_same_length(xr, yr)

def eq_same_count(xs: List<&2, A.CypherMapEntry>, ys: List<&2, A.CypherMapEntry>) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          True{}
        case y <> yr:
          False{}
    case x <> xr:
      match ys:
        case Nil{}:
          False{}
        case y <> yr:
          eq_same_count(xr, yr)

def eq_has_key(+key: String, entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case A.cypher_map_entry{entry_key, value} <> rest:
      Bool.pick(Bool, String.eq(key, entry_key), True{}, eq_has_key(key, rest))

# the value of a key (the first entry with it), null where there is none
def eq_key_value(+key: String, entries: List<&2, A.CypherMapEntry>) -> A.CypherValue:
  match entries:
    case Nil{}:
      A.cypher_null{}
    case A.cypher_map_entry{entry_key, value} <> rest:
      Bool.pick(A.CypherValue, String.eq(key, entry_key), value, eq_key_value(key, rest))

# every key of xs is a key of ys
def eq_keys_in(xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case A.cypher_map_entry{key, value} <> rest:
      Bool.and(eq_has_key(key, ys), eq_keys_in(rest, ys))

# as many entries, and the same keys
def eq_same_keys(+xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> Bool:
  Bool.and(eq_same_count(xs, ys), Bool.and(eq_keys_in(xs, ys), eq_keys_in(ys, xs)))

def is_float_value(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_float{_}:
      True{}
    case _:
      False{}

def number_as_float(+value: A.CypherValue) -> Maybe<&2, FL.F64>:
  match value:
    case A.cypher_integer{_}:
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

# A structural recursion on the left value. inside: the two lists are known
# to be as long, or the left map's keys to be keys of the right map (the
# recursion's own calls on a list's or a map's rest; ternary_eq starts it off).
def ternary_eq_in(+left: A.CypherValue, +right: A.CypherValue, +inside: Bool) -> Maybe<&2, Bool>:
  match left right:
    case A.cypher_null{} _:
      None{}
    case _ A.cypher_null{}:
      None{}
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      Some{True{}}
    case A.cypher_list{+x <> +xs} A.cypher_list{+y <> +ys}:
      match inside:
        case True{}:
          ternary_and(ternary_eq_in(x, y, False{}), ternary_eq_in(A.cypher_list{xs}, A.cypher_list{ys}, True{}))
        case False{}:
          Bool.pick(
            Maybe<&2, Bool>,
            eq_same_length(xs, ys),
            ternary_and(ternary_eq_in(x, y, False{}), ternary_eq_in(A.cypher_list{xs}, A.cypher_list{ys}, True{})),
            Some{False{}}
          )
    case A.cypher_list{_} A.cypher_list{_}:
      Some{False{}}
    case A.cypher_map{Nil{}} A.cypher_map{Nil{}}:
      Some{True{}}
    case A.cypher_map{Nil{}} A.cypher_map{_ <> _}:
      Some{inside}
    case A.cypher_map{A.cypher_map_entry{+key, +value} <> +rest} A.cypher_map{+ys}:
      match inside:
        case True{}:
          ternary_and(ternary_eq_in(value, eq_key_value(key, ys), False{}), ternary_eq_in(A.cypher_map{rest}, A.cypher_map{ys}, True{}))
        case False{}:
          Bool.pick(
            Maybe<&2, Bool>,
            eq_same_keys(A.cypher_map_entry{key, value} <> rest, ys),
            ternary_and(ternary_eq_in(value, eq_key_value(key, ys), False{}), ternary_eq_in(A.cypher_map{rest}, A.cypher_map{ys}, True{})),
            Some{False{}}
          )
    case _ _:
      Some{scalar_eq(left, right)}

def ternary_eq(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, Bool>:
  ternary_eq_in(left, right, False{})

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
  R.eval_ok{ternary_value(negate, ternary_eq(left, right))}

def comparison_order(
  +op: A.CypherBinaryOp,
  +order: Cmp
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_lt{}:
      Bool.pick(R.CypherEval<A.CypherValue>, Cmp.is_lt(order), R.eval_ok{A.cypher_bool{True{}}}, R.eval_ok{A.cypher_bool{False{}}})
    case A.binary_le{}:
      Bool.pick(R.CypherEval<A.CypherValue>, Cmp.is_gt(order), R.eval_ok{A.cypher_bool{False{}}}, R.eval_ok{A.cypher_bool{True{}}})
    case A.binary_gt{}:
      Bool.pick(R.CypherEval<A.CypherValue>, Cmp.is_gt(order), R.eval_ok{A.cypher_bool{True{}}}, R.eval_ok{A.cypher_bool{False{}}})
    case A.binary_ge{}:
      Bool.pick(R.CypherEval<A.CypherValue>, Cmp.is_lt(order), R.eval_ok{A.cypher_bool{False{}}}, R.eval_ok{A.cypher_bool{True{}}})
    case _:
      R.eval_error{R.runtime_type_error{"comparison operator", "operator"}}

# --- Ordering comparison (<, <=, >, >=) ---------------------------------------
# Lists compare element by element, then by length; the first pair that is
# not equal decides. A null in that position (or values of different kinds)
# makes the result null, and NaN makes every ordering false.

type CypherCmp3 is Data:
  cmp3_order{order: Cmp}
  cmp3_null{}
  cmp3_false{}

# a difference between two maps' values, and its position in key order
type CypherCmpBest is Data:
  cmp_best{position: U32, result: CypherCmp3}

# what compare3_in does with its two values
type CypherCmpWalk is Data:
  # compares them (the start of every comparison)
  cmp_values{}
  # they are the rests of two lists whose earlier elements compared as prev
  cmp_list_rest{prev: CypherCmp3}
  # left holds a map's remaining entries; all: every entry of that map;
  # values: the other map's values in key order; best: the difference at the
  # earliest key-order position so far
  cmp_map_rest{all: List<&2, A.CypherMapEntry>, values: List<&2, A.CypherValue>, best: CypherCmpBest}

def value_is_nan(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_float{x}:
      FL.is_nan(x)
    case _:
      False{}

def cmp3_is_eq(+c: CypherCmp3) -> Bool:
  match c:
    case cmp3_order{EQ{}}:
      True{}
    case _:
      False{}

# c when it decides, else next
def cmp3_or(+c: CypherCmp3, +next: CypherCmp3) -> CypherCmp3:
  Bool.pick(CypherCmp3, cmp3_is_eq(c), next, c)

# c when it decides, else what next computes (a match: compiled code runs
# next only when needed)
def cmp3_then(+c: CypherCmp3, next: Unit -> CypherCmp3) -> CypherCmp3:
  match c:
    case cmp3_order{EQ{}}:
      next(Unit{})
    case _:
      c

# values of different kinds do not compare (null); NaN against a number makes
# every ordering false (NaN > 'a' is null, NaN > 1 is false)
def cmp_scalar.order(order: Maybe<&2, Cmp>, nan: Bool) -> CypherCmp3:
  match order:
    case None{}:
      cmp3_null{}
    case Some{o}:
      Bool.pick(CypherCmp3, nan, cmp3_false{}, cmp3_order{o})

def cmp_scalar(+left: A.CypherValue, +right: A.CypherValue) -> CypherCmp3:
  cmp_scalar.order(R.compare_values(left, right), Bool.or(value_is_nan(left), value_is_nan(right)))

# Regular maps (CIP2016-06-14): a map with a null value is incomparable; the
# order between maps is left to implementations: by size, then the sorted
# keys, then the values in key order (as Neo4j does).
def cmp_map_has_null(entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case A.cypher_map_entry{_, A.cypher_null{}} <> _:
      True{}
    case _ <> rest:
      cmp_map_has_null(rest)

def cmp_entry_insert(sorted: List<&2, A.CypherMapEntry>, +entry: A.CypherMapEntry) -> List<&2, A.CypherMapEntry>:
  match sorted:
    case Nil{}:
      [entry]
    case +head <> +rest:
      match head entry:
        case A.cypher_map_entry{+other, _} A.cypher_map_entry{+key, _}:
          Bool.pick(List<&2, A.CypherMapEntry>, String.is_lt(key, other), entry <> head <> rest, head <> cmp_entry_insert(rest, entry))

def cmp_entries_sort(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match entries:
    case Nil{}:
      Nil{}
    case entry <> rest:
      cmp_entry_insert(cmp_entries_sort(rest), entry)

def cmp_entry_keys(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherValue>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry{key, _} <> rest:
      A.cypher_string{key} <> cmp_entry_keys(rest)

def cmp_entry_values(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherValue>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry{_, value} <> rest:
      value <> cmp_entry_values(rest)

# two sorted key lists, element by element: the first difference
def cmp_keys(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> CypherCmp3:
  match xs ys:
    case x <> xr y <> yr:
      cmp3_or(cmp_scalar(x, y), cmp_keys(xr, yr))
    case _ _:
      cmp3_order{EQ{}}

# what decides two maps before their values: a null value makes them
# incomparable, then the sizes, then the sorted keys
def cmp_map_head(+xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> CypherCmp3:
  +sx = cmp_entries_sort(xs)
  +sy = cmp_entries_sort(ys)
  Bool.pick(
    CypherCmp3,
    Bool.or(cmp_map_has_null(xs), cmp_map_has_null(ys)),
    cmp3_null{},
    cmp3_or(
      cmp3_order{R.runtime_u32_compare(R.runtime_list_length(A.CypherMapEntry, sx), R.runtime_list_length(A.CypherMapEntry, sy))},
      cmp_keys(cmp_entry_keys(sx), cmp_entry_keys(sy))
    )
  )

def cmp_count_less(+key: String, entries: List<&2, A.CypherMapEntry>, +n: U32) -> U32:
  match entries:
    case Nil{}:
      n
    case A.cypher_map_entry{other, _} <> rest:
      cmp_count_less(key, rest, Bool.pick(U32, String.is_lt(other, key), U32.add(n, 1), n))

def cmp_count_equal(+key: String, entries: List<&2, A.CypherMapEntry>, +n: U32) -> U32:
  match entries:
    case Nil{}:
      n
    case A.cypher_map_entry{other, _} <> rest:
      cmp_count_equal(key, rest, Bool.pick(U32, String.eq(other, key), U32.add(n, 1), n))

# the position cmp_entries_sort gives an entry with this key, from the
# entries after it and all the map's entries: behind every smaller key, and
# behind the later entries with the same key (each insertion goes after equal
# keys, and the later entries are inserted first)
def cmp_rank(+key: String, after: List<&2, A.CypherMapEntry>, all: List<&2, A.CypherMapEntry>) -> U32:
  U32.add(cmp_count_less(key, all, 0), cmp_count_equal(key, after, 0))

def cmp_nth(values: List<&2, A.CypherValue>, +n: U32) -> A.CypherValue:
  match values:
    case Nil{}:
      A.cypher_null{}
    case value <> rest:
      Bool.pick(A.CypherValue, U32.is_eq(n, 0), value, cmp_nth(rest, U32.sub(n, 1)))

# keeps the difference at the earlier key-order position
def cmp_best_add(+best: CypherCmpBest, +position: U32, +result: CypherCmp3) -> CypherCmpBest:
  match best:
    case cmp_best{+at, +found}:
      Bool.pick(
        CypherCmpBest,
        Bool.and(Bool.not(cmp3_is_eq(result)), U32.is_lt(position, at)),
        cmp_best{position, result},
        cmp_best{at, found}
      )

# A structural recursion on the left value (lists element by element, then
# by length; maps as cmp_map_head, then their values in key order: the first
# difference decides). A map's values are compared in its own entry order,
# each at its key-order position, and the earliest difference is kept: the
# same answer as comparing them in key order.
def compare3_in(+left: A.CypherValue, +right: A.CypherValue, +walk: CypherCmpWalk) -> CypherCmp3:
  match left right walk:
    case A.cypher_map{Nil{}} _ cmp_map_rest{_, _, cmp_best{_, result}}:
      result
    case A.cypher_map{A.cypher_map_entry{+key, value} <> +rest} _ cmp_map_rest{+all, +values, best}:
      +position = cmp_rank(key, rest, all)
      compare3_in(
        A.cypher_map{rest},
        right,
        cmp_map_rest{all, values, cmp_best_add(best, position, compare3_in(value, cmp_nth(values, position), cmp_values{}))}
      )
    case _ _ cmp_map_rest{_, _, _}:
      cmp3_null{}
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}} cmp_list_rest{prev}:
      prev
    case A.cypher_list{Nil{}} A.cypher_list{_ <> _} cmp_list_rest{prev}:
      cmp3_or(prev, cmp3_order{LT{}})
    case A.cypher_list{_ <> _} A.cypher_list{Nil{}} cmp_list_rest{prev}:
      cmp3_or(prev, cmp3_order{GT{}})
    case A.cypher_list{x <> xs} A.cypher_list{y <> ys} cmp_list_rest{cmp3_order{EQ{}}}:
      compare3_in(A.cypher_list{xs}, A.cypher_list{ys}, cmp_list_rest{compare3_in(x, y, cmp_values{})})
    case A.cypher_list{_ <> _} A.cypher_list{_ <> _} cmp_list_rest{prev}:
      prev
    case _ _ cmp_list_rest{_}:
      cmp3_null{}
    case A.cypher_null{} _ _:
      cmp3_null{}
    case _ A.cypher_null{} _:
      cmp3_null{}
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}} _:
      cmp3_order{EQ{}}
    case A.cypher_list{Nil{}} A.cypher_list{_ <> _} _:
      cmp3_order{LT{}}
    case A.cypher_list{_ <> _} A.cypher_list{Nil{}} _:
      cmp3_order{GT{}}
    case A.cypher_list{x <> xs} A.cypher_list{y <> ys} _:
      compare3_in(A.cypher_list{xs}, A.cypher_list{ys}, cmp_list_rest{compare3_in(x, y, cmp_values{})})
    case A.cypher_map{Nil{}} A.cypher_map{ys} _:
      cmp_map_head(Nil{}, ys)
    case A.cypher_map{A.cypher_map_entry{+key, +value} <> +rest} A.cypher_map{+ys} _:
      +xs : List<&2, A.CypherMapEntry> = A.cypher_map_entry{key, value} <> rest
      +values = cmp_entry_values(cmp_entries_sort(ys))
      +position = cmp_rank(key, rest, xs)
      cmp3_then(
        cmp_map_head(xs, ys),
        _ => compare3_in(
          A.cypher_map{rest},
          right,
          cmp_map_rest{xs, values, cmp_best_add(cmp_best{4294967295, cmp3_order{EQ{}}}, position, compare3_in(value, cmp_nth(values, position), cmp_values{}))}
        )
      )
    case _ _ _:
      cmp_scalar(left, right)

def compare3(left: A.CypherValue, right: A.CypherValue) -> CypherCmp3:
  compare3_in(left, right, cmp_values{})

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

# an integer operation's result (None: it overflowed); an operand that is not
# an integer is a type error
def integer_result(+left: A.CypherValue, +right: A.CypherValue, result: Maybe<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    I.is_integer(left),
    Bool.pick(R.CypherEval<A.CypherValue>, I.is_integer(right), checked_wide(result), R.type_error("integer", right)),
    R.type_error("integer", left)
  )

def integer_division_result(+left: A.CypherValue, +right: A.CypherValue, result: Maybe<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, I.is_zero(right), R.eval_error{R.runtime_division_by_zero{}}, integer_result(left, right, result))

def pow_integer_values(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match right:
    case A.cypher_integer{W.W64{+hi, lo}}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_zero(hi),
        integer_result(left, right, I.integer_pow(left, lo)),
        R.type_error("non-negative integer exponent", right)
      )
    case _:
      R.type_error("non-negative integer exponent", right)

def apply_integer_arithmetic(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_add{}:
      integer_result(left, right, I.integer_add(left, right))
    case A.binary_sub{}:
      integer_result(left, right, I.integer_sub(left, right))
    case A.binary_mul{}:
      integer_result(left, right, I.integer_mul(left, right))
    case A.binary_div{}:
      integer_division_result(left, right, I.integer_div(left, right))
    case A.binary_mod{}:
      integer_division_result(left, right, I.integer_mod(left, right))
    case A.binary_pow{}:
      pow_integer_values(left, right)
    case _:
      R.type_error("arithmetic operator", left)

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
      R.type_error("number", left),
      left_number => maybe_fold(
        FL.F64,
        R.CypherEval<A.CypherValue>,
        number_as_float(right),
        R.type_error("number", right),
        right_number => apply_float_arithmetic(op, left_number, right_number)
      )
    ),
    apply_integer_arithmetic(op, left, right)
  )

def temporal_or(
  r: T.TResult,
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match r:
    case T.t_ok{v}:
      R.eval_ok{v}
    case T.t_err{m}:
      R.eval_error{R.runtime_argument_error{"temporal arithmetic", m}}
    case T.t_none{}:
      numeric_fallback(op, left, right)

def add_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  temporal_or(T.temporal_add(left, right), A.binary_add{}, left, right)

# string + number (either order) concatenates the number's text: an extension
# (openCypher defines + on two strings), as Neo4j does ('a' + 1 is 'a1')
def is_number_value(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_integer{_}:
      True{}
    case A.cypher_float{_}:
      True{}
    case _:
      False{}

def concat_number_text(+text: String, +number: A.CypherValue, +number_first: Bool) -> R.CypherEval<A.CypherValue>:
  maybe_fold(
    String,
    R.CypherEval<A.CypherValue>,
    R.scalar_string(number),
    R.eval_error{R.runtime_type_error{"string or number", R.value_type(number)}},
    +digits => R.eval_ok{A.cypher_string{Bool.pick(String, number_first, String.append(digits, text), String.append(text, digits))}}
  )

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
    case A.cypher_string{+left_text} _:
      Bool.pick(R.CypherEval<A.CypherValue>, is_number_value(right), concat_number_text(left_text, right, False{}), add_temporal_values(left, right))
    case _ A.cypher_string{+right_text}:
      Bool.pick(R.CypherEval<A.CypherValue>, is_number_value(left), concat_number_text(right_text, left, True{}), add_temporal_values(left, right))
    case _ _:
      add_temporal_values(left, right)

def sub_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  temporal_or(T.temporal_sub(left, right), A.binary_sub{}, left, right)

def sub_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      sub_temporal_values(left, right)

def mul_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  temporal_or(T.temporal_mul(left, right), A.binary_mul{}, left, right)

def mul_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_null{} _:
      R.eval_ok{A.cypher_null{}}
    case _ A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _ _:
      mul_temporal_values(left, right)

def div_temporal_values(+left: A.CypherValue, +right: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  temporal_or(T.temporal_div(left, right), A.binary_div{}, left, right)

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
        R.type_error("number", left),
        left_number => maybe_fold(
          FL.F64,
          R.CypherEval<A.CypherValue>,
          number_as_float(right),
          R.type_error("number", right),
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
      R.type_error("arithmetic operator", left)

# STARTS WITH, ENDS WITH, CONTAINS: on two strings; null otherwise (a null
# operand, or not strings, lists included)
def string_predicate_values(
  ~test: String -> String -> Bool,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match left right:
    case A.cypher_string{text} A.cypher_string{part}:
      R.eval_ok{A.cypher_bool{test(text, part)}}
    case _ _:
      R.eval_ok{A.cypher_null{}}

def apply_string_predicate(
  +op: A.CypherBinaryOp,
  +left: A.CypherValue,
  +right: A.CypherValue
) -> R.CypherEval<A.CypherValue>:
  match op:
    case A.binary_starts_with{}:
      string_predicate_values(~(t => p => String.starts_with(t, p)), left, right)
    case A.binary_ends_with{}:
      string_predicate_values(~(t => p => String.ends_with(t, p)), left, right)
    case A.binary_contains{}:
      string_predicate_values(~(t => p => String.contains(t, p)), left, right)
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
          R.type_error("string key", left)
    case _:
      R.type_error("list or map", right)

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
      R.type_error("list, string, or bytes", base)

def apply_negative_index(
  +base: A.CypherValue,
  +magnitude: U32
) -> R.CypherEval<A.CypherValue>:
  maybe_fold(
    U32,
    R.CypherEval<A.CypherValue>,
    R.size_value(base),
    R.type_error("list, string, or bytes", base),
    +length => Bool.pick(
      R.CypherEval<A.CypherValue>,
      U32.is_gt(magnitude, length),
      R.eval_ok{A.cypher_null{}},
      apply_index_integer(base, U32.sub(length, magnitude))
    )
  )

# an index past 32 bits is outside every list
def apply_index_magnitude(+base: A.CypherValue, +negative: Bool, magnitude: W.W64) -> R.CypherEval<A.CypherValue>:
  match magnitude:
    case W.W64{high, +low}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        U32.is_zero(high),
        Bool.pick(R.CypherEval<A.CypherValue>, negative, apply_negative_index(base, low), apply_index_integer(base, low)),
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
          R.type_error("integer or null", index)
        case A.cypher_string{_}:
          R.type_error("integer or null", index)
        case A.cypher_bytes{_}:
          R.type_error("integer or null", index)
        case _:
          maybe_fold(
            A.CypherValue,
            R.CypherEval<A.CypherValue>,
            R.property_get(base, key),
            R.eval_ok{A.cypher_null{}},
            value => R.eval_ok{value}
          )
    case A.cypher_integer{+n}:
      apply_index_magnitude(base, W.i64_is_neg(n), W.i64_abs(n))
    case _:
      R.type_error("integer or null", index)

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
    maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.slice_value(base, start, stop, step), R.type_error("list, string, or bytes", base), value => R.eval_ok{value})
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
  R.eval_bind(
    U32,
    A.CypherValue,
    true_count_values_go(values, 0),
    count => Bool.pick(
      R.CypherEval<A.CypherValue>,
      U32.is_ne(count, 0),
      R.eval_ok{A.cypher_bool{False{}}},
      Bool.pick(R.CypherEval<A.CypherValue>, values_have_null(values), R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_bool{True{}}})
    )
  )

def single_values(+values: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(
    U32,
    A.CypherValue,
    true_count_values_go(values, 0),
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
      List.append(&2, A.CypherValue, Bool.pick(List<&2, A.CypherValue>, R.runtime_list_member(A.CypherValue, R.value_eq, value, rest), Nil{}, [value]), distinct_values(rest))

type CypherFunctionKind is Data:
  function_unknown{name: String}
  function_map_projection{}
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
  function_stdev{}
  function_stdevp{}
  # pi, sin, ..., left, trim, ..., isEmpty: see ExtraFunctions.bend
  function_extra{}

# the key is matched and the name kept apart: a default arm that used the
# matched string would rebuild it in every arm that falls through
def function_kind_extra.go(key: String, +name: String) -> CypherFunctionKind:
  match key:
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
    case "stdev":
      function_stdev{}
    case "stdevp":
      function_stdevp{}
    # var{...} map projections, desugared by the parser (no query can write this name)
    case "$mapprojection":
      function_map_projection{}
    # pi, sin, ..., left, trim, ..., isEmpty: evaluated in ExtraFunctions.bend. The names
    # are listed here, in this one match, and not looked up through XF.is_extra from
    # the default case: a string match copies its default into every branch of the
    # trie it compiles to, and the checker unfolded the second match in each copy
    # (2 GB more for every module that imports this one).
    case "pi":
      function_extra{}
    case "e":
      function_extra{}
    case "sin":
      function_extra{}
    case "cos":
      function_extra{}
    case "tan":
      function_extra{}
    case "cot":
      function_extra{}
    case "asin":
      function_extra{}
    case "acos":
      function_extra{}
    case "atan":
      function_extra{}
    case "atan2":
      function_extra{}
    case "degrees":
      function_extra{}
    case "radians":
      function_extra{}
    case "haversin":
      function_extra{}
    case "exp":
      function_extra{}
    case "log":
      function_extra{}
    case "log10":
      function_extra{}
    case "left":
      function_extra{}
    case "right":
      function_extra{}
    case "ltrim":
      function_extra{}
    case "rtrim":
      function_extra{}
    case "trim":
      function_extra{}
    case "replace":
      function_extra{}
    case "toupper":
      function_extra{}
    case "isempty":
      function_extra{}
    case _:
      function_unknown{name}

def function_kind_extra(+name: String) -> CypherFunctionKind:
  function_kind_extra.go(name, name)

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

def is_stdev_aggregate(+name: String) -> Bool:
  Bool.or(String.eq(name, "stdev"), String.eq(name, "stdevp"))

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
              Bool.or(is_percentile_aggregate(name), is_stdev_aggregate(name))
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
              R.eval_ok{A.int(0)}
    case A.cypher_null{} <> rest:
      sum_values_go(rest, integer_acc, float_acc, saw_float, saw_value)
    case A.cypher_integer{n} <> rest:
      +number : A.CypherValue = A.cypher_integer{n}
      R.eval_bind(
        A.CypherValue,
        A.CypherValue,
        add_values(integer_acc, number),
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
    case A.cypher_integer{n} <> rest:
      average_values_go(rest, FL.add(acc, I.integer_to_float(A.cypher_integer{n})), U32.add(count, 1))
    case A.cypher_float{number} <> rest:
      average_values_go(rest, FL.add(acc, number), U32.add(count, 1))
    case _ <> _:
      R.eval_error{R.runtime_invalid_aggregate{"avg"}}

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
          extremum_values_go(name, rest, Bool.pick(Maybe<&2, A.CypherValue>, Bool.or(Bool.and(String.eq(name, "min"), Cmp.is_lt(order)), Bool.and(String.eq(name, "max"), Cmp.is_gt(order))), Some{value}, Some{best}))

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
      R.eval_ok{A.int(count_non_null_values_go(selected, 0))}
    case function_collect{}:
      R.eval_ok{A.cypher_list{non_null_values_go(selected, Nil{})}}
    case function_sum{}:
      sum_values_go(selected, A.int(0), FL.F64{0, 0}, False{}, False{})
    case function_avg{}:
      average_values_go(selected, FL.F64{0, 0}, 0)
    case function_min{}:
      extremum_values_go(name, selected, None{})
    case function_max{}:
      extremum_values_go(name, selected, None{})
    case function_stdev{}:
      XF.stdev_values(selected, False{})
    case function_stdevp{}:
      XF.stdev_values(selected, True{})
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
    Cmp,
    Bool,
    R.compare_values(left, right),
    False{},
    order => Bool.not(Cmp.is_gt(order))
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
  R.eval_bind(
    List<&2, A.CypherValue>,
    A.CypherValue,
    percentile_values_go(name, selected, Nil{}),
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

def float_to_integer.parts(negative: Bool, w: W.W64) -> R.CypherEval<A.CypherValue>:
  checked_wide(I.of_w64(W.i64_signed(negative, w)))

def float_to_integer.m(m: Maybe<&2, W.W64>, negative: Bool) -> R.CypherEval<A.CypherValue>:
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
      R.type_error("number or string", value)

def to_float_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_float{_}:
      R.eval_ok{value}
    case A.cypher_integer{_}:
      R.eval_ok{A.cypher_float{I.integer_to_float(value)}}
    case A.cypher_string{text}:
      maybe_fold(
        FL.F64,
        R.CypherEval<A.CypherValue>,
        parse_float_text(text),
        R.eval_ok{A.cypher_null{}},
        +number => Bool.pick(R.CypherEval<A.CypherValue>, FL.eq(number, number), R.eval_ok{A.cypher_float{number}}, R.type_error("finite decimal string", value))
      )
    case _:
      R.type_error("number or string", value)

def to_string_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      maybe_fold(String, R.CypherEval<A.CypherValue>, R.scalar_string(value), R.type_error("scalar value", value), text => R.eval_ok{A.cypher_string{text}})

def coalesce_values(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case Nil{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_null{} <> rest:
      coalesce_values(rest)
    case value <> _:
      R.eval_ok{value}

def temporal_eval(+name: String, r: T.TResult) -> R.CypherEval<A.CypherValue>:
  match r:
    case T.t_ok{v}:
      R.eval_ok{v}
    case T.t_err{m}:
      R.eval_error{R.runtime_argument_error{name, m}}
    case T.t_none{}:
      R.eval_error{R.runtime_unknown_function{name}}

# timestamp(): the statement clock's epoch milliseconds
def timestamp_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case Nil{}:
      R.eval_ok{A.int(0)}
    case _:
      arity_error("timestamp", 0, R.runtime_list_length(A.CypherValue, args))

def temporal_value(
  +name: String,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(R.CypherEval<A.CypherValue>, String.eq(name, "timestamp"), timestamp_value(args), temporal_eval(name, T.temporal_construct_full(name, args)))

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
      R.type_error("node or relationship", value)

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
      R.type_error("list or string", value)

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
      Bool.pick(R.CypherEval<A.CypherValue>, I.is_negative(value), checked_wide(I.integer_negate(value)), R.eval_ok{value})
    case A.cypher_float{number}:
      R.eval_ok{A.cypher_float{float_abs(number)}}
    case _:
      R.type_error("number", value)

def sign_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_float{number}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        FL.lt(number, FL.F64{0, 0}),
        R.eval_ok{A.neg_int(1)},
        Bool.pick(R.CypherEval<A.CypherValue>, FL.gt(number, FL.F64{0, 0}), R.eval_ok{A.int(1)}, R.eval_ok{A.int(0)})
      )
    case _:
      maybe_fold(
        Cmp,
        R.CypherEval<A.CypherValue>,
        I.integer_compare(value, A.int(0)),
        R.type_error("number", value),
        +comparison => Bool.pick(
          R.CypherEval<A.CypherValue>,
          Cmp.is_lt(comparison),
          R.eval_ok{A.neg_int(1)},
          Bool.pick(R.CypherEval<A.CypherValue>, Cmp.is_gt(comparison), R.eval_ok{A.int(1)}, R.eval_ok{A.int(0)})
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
      R.type_error("boolean or string", value)

def reverse_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_list{items}:
      R.eval_ok{A.cypher_list{List.reverse(&2, A.CypherValue, items)}}
    case A.cypher_string{text}:
      R.eval_ok{A.cypher_string{String.reverse(text)}}
    case _:
      R.type_error("list or string", value)

def float_math_value(
  +value: A.CypherValue,
  math: FL.F64 -> FL.F64
) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      maybe_fold(FL.F64, R.CypherEval<A.CypherValue>, number_as_float(value), R.type_error("number", value), number => R.eval_ok{A.cypher_float{math(number)}})

# sqrt of a negative number is null (openCypher 9 reference)
def sqrt_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      maybe_fold(
        FL.F64,
        R.CypherEval<A.CypherValue>,
        number_as_float(value),
        R.type_error("number", value),
        +number => Bool.pick(R.CypherEval<A.CypherValue>, FL.lt(number, FL.F64{0, 0}), R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_float{float_sqrt(number)}})
      )

def range_values_stop(stop_ok: Bool, acc: List<&2, A.CypherValue>) -> R.CypherEval<List<&2, A.CypherValue>>:
  match stop_ok:
    case True{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case False{}:
      R.eval_error{R.runtime_fuel_exhausted{}}

# whether the range goes on from current: ok True (another value), ok False
# (done), or the argument error when a value is not an integer
def range_continues(+current: A.CypherValue, +end: A.CypherValue, +step: A.CypherValue) -> R.CypherEval<Bool>:
  maybe_fold(
    Cmp,
    R.CypherEval<Bool>,
    I.integer_compare(step, A.int(0)),
    R.eval_error{R.runtime_argument_error{"range", "integer arguments required"}},
    +step_cmp => maybe_fold(
      Cmp,
      R.CypherEval<Bool>,
      I.integer_compare(current, end),
      R.eval_error{R.runtime_argument_error{"range", "integer arguments required"}},
      +current_cmp => R.eval_ok{Bool.pick(Bool, Cmp.is_gt(step_cmp), Bool.not(Cmp.is_gt(current_cmp)), Bool.not(Cmp.is_lt(current_cmp)))}
    )
  )

# more: range_continues(current, end, step), a parameter so the recursion is
# under a match (compiled code evaluates both arguments of a Bool.pick)
def range_values_go(
  +fuel: Nat,
  more: R.CypherEval<Bool>,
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
      match more:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{False{}}:
          R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
        case R.eval_ok{True{}}:
          R.eval_bind(
            A.CypherValue,
            List<&2, A.CypherValue>,
            checked_wide(I.integer_add(current, step)),
            +next => range_values_go(next_fuel, range_continues(next, end, step), next, end, step, current <> acc, stop_ok)
          )

# each check is a match: the values are built only for a valid range (compiled
# code evaluates both arguments of a Bool.pick, and a zero step never ends)
def range_build(+start: A.CypherValue, +end: A.CypherValue, +step: A.CypherValue, fuel: Nat, stop_ok: Bool) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(
    List<&2, A.CypherValue>,
    A.CypherValue,
    range_values_go(fuel, range_continues(start, end, step), start, end, step, Nil{}, stop_ok),
    values => R.eval_ok{A.cypher_list{values}}
  )

def range_nonzero(zero: Bool, +start: A.CypherValue, +end: A.CypherValue, +step: A.CypherValue, fuel: Nat, stop_ok: Bool) -> R.CypherEval<A.CypherValue>:
  match zero:
    case True{}:
      argument_error("range", "step must not be zero")
    case False{}:
      range_build(start, end, step, fuel, stop_ok)

def range_integers(ints: Bool, +start: A.CypherValue, +end: A.CypherValue, +step: A.CypherValue, fuel: Nat, stop_ok: Bool) -> R.CypherEval<A.CypherValue>:
  match ints:
    case True{}:
      range_nonzero(I.is_zero(step), start, end, step, fuel, stop_ok)
    case False{}:
      argument_error("range", "integer arguments required")

def range_nonnull(nulls: Bool, +start: A.CypherValue, +end: A.CypherValue, +step: A.CypherValue, fuel: Nat, stop_ok: Bool) -> R.CypherEval<A.CypherValue>:
  match nulls:
    case True{}:
      R.eval_ok{A.cypher_null{}}
    case False{}:
      range_integers(Bool.and(I.is_integer(start), Bool.and(I.is_integer(end), I.is_integer(step))), start, end, step, fuel, stop_ok)

def range_value_step(
  +start: A.CypherValue,
  +end: A.CypherValue,
  +step: A.CypherValue,
  fuel: Nat,
  stop_ok: Bool
) -> R.CypherEval<A.CypherValue>:
  range_nonnull(values_have_null([start, end, step]), start, end, step, fuel, stop_ok)

def range_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [start, end]:
      range_value_step(start, end, A.int(1), 1073741824n, False{})
    case [start, end, step]:
      range_value_step(start, end, step, 1073741824n, False{})
    case _:
      arity_error("range", 2, R.runtime_list_length(A.CypherValue, args))

# range(...) cut to its first `cap` values (for an UNWIND whose rows past `cap` are never read)
def range_value_capped(+args: List<&2, A.CypherValue>, cap: Nat) -> R.CypherEval<A.CypherValue>:
  match args:
    case [start, end]:
      range_value_step(start, end, A.int(1), cap, True{})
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
      R.type_error("string", value)
    case [_, value]:
      R.type_error("string", value)
    case _:
      arity_error("split", 2, R.runtime_list_length(A.CypherValue, args))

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
      maybe_fold(U32, R.CypherEval<A.CypherValue>, I.to_u32(start), argument_error("substring", "start must be a non-negative integer"), number => R.eval_ok{substring_apply(text, number, None{})})
    case [A.cypher_string{text}, start, length]:
      maybe_fold(
        U32,
        R.CypherEval<A.CypherValue>,
        I.to_u32(start),
        argument_error("substring", "start and length must be non-negative integers"),
        start_number => maybe_fold(
          U32,
          R.CypherEval<A.CypherValue>,
          I.to_u32(length),
          argument_error("substring", "start and length must be non-negative integers"),
          length_number => R.eval_ok{substring_apply(text, start_number, Some{length_number})}
        )
      )
    case [value, _]:
      R.type_error("string", value)
    case [_, value]:
      R.type_error("integer", value)
    case _:
      arity_error("substring", 2, R.runtime_list_length(A.CypherValue, args))

def to_lower_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case A.cypher_string{text}:
      R.eval_ok{A.cypher_string{String.to_lower(text)}}
    case _:
      R.type_error("string", value)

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

# --- Map projection -------------------------------------------------------------

def mp_has_star(entries: List<&2, A.CypherMapEntry>) -> Bool:
  List.any(~&2, ~A.CypherMapEntry, ~(entry => String.eq(R.map_key(entry), "$star")), entries)

def mp_without_star(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match entries:
    case Nil{}:
      Nil{}
    case +entry <> +rest:
      List.append(&2, A.CypherMapEntry, Bool.pick(List<&2, A.CypherMapEntry>, String.eq(R.map_key(entry), "$star"), Nil{}, [entry]), mp_without_star(rest))

def mp_key_in(+key: String, entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case entry <> rest:
      Bool.or(String.eq(R.map_key(entry), key), mp_key_in(key, rest))

# the base's entries that the projection does not name
def mp_base_rest(base: List<&2, A.CypherMapEntry>, +explicit: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match base:
    case Nil{}:
      Nil{}
    case +entry <> +rest:
      List.append(&2, A.CypherMapEntry, Bool.pick(List<&2, A.CypherMapEntry>, mp_key_in(R.map_key(entry), explicit), Nil{}, [entry]), mp_base_rest(rest, explicit))

def mp_base_entries(+base: A.CypherValue) -> R.CypherEval<List<&2, A.CypherMapEntry>>:
  match base:
    case A.cypher_node{A.cypher_node_value{_, _, properties}}:
      R.eval_ok{properties}
    case A.cypher_relationship{A.cypher_relationship_value{_, _, _, _, properties}}:
      R.eval_ok{properties}
    case A.cypher_map{entries}:
      R.eval_ok{entries}
    case _:
      R.eval_error{R.runtime_type_error{"node, relationship or map", R.value_type(base)}}

# var{.a, b: e, .*}: the named entries, plus all of var's own with .*; null for a null var
def map_projection_value(+base: A.CypherValue, +entries: List<&2, A.CypherMapEntry>) -> R.CypherEval<A.CypherValue>:
  match base:
    case A.cypher_null{}:
      R.eval_ok{A.cypher_null{}}
    case _:
      +explicit = mp_without_star(entries)
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        mp_has_star(entries),
        R.eval_bind(
          List<&2, A.CypherMapEntry>,
          A.CypherValue,
          mp_base_entries(base),
          own => R.eval_ok{A.cypher_map{List.append(&2, A.CypherMapEntry, explicit, mp_base_rest(own, explicit))}}
        ),
        R.eval_ok{A.cypher_map{explicit}}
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
        case function_map_projection{}:
          match args:
            case [base, A.cypher_map{entries}]:
              map_projection_value(base, entries)
            case _:
              arity_error(original_name, 2, R.runtime_list_length(A.CypherValue, args))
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
        case function_stdev{}:
          function_aggregate(name, distinct, args)
        case function_stdevp{}:
          function_aggregate(name, distinct, args)
        case function_extra{}:
          XF.apply_extra(original_name, name, args)
        case function_size{}:
          match args:
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              maybe_fold(U32, R.CypherEval<A.CypherValue>, R.size_value(value), R.type_error("sized value", value), size => R.eval_ok{A.int(size)})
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
                head_missing(value),
                item => R.eval_ok{item}
              )
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_tail{}:
          match args:
            case [value]:
              maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.tail_value(value), R.type_error("list or string", value), tail => R.eval_ok{tail})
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
              R.type_error("map, node, or relationship", value)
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
              R.type_error("node", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_type{}:
          match args:
            case [A.cypher_relationship{A.cypher_relationship_value{_, kind, _, _, _}}]:
              R.eval_ok{A.cypher_string{kind}}
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              R.type_error("relationship", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_id{}:
          match args:
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              R.eval_bind(String, A.CypherValue, function_entity_id(value), id => R.eval_ok{A.cypher_string{id}})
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
              R.type_error("relationship", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_end_node{}:
          match args:
            case [A.cypher_relationship{A.cypher_relationship_value{_, _, _, end, _}}]:
              endpoint(db, end)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              R.type_error("relationship", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_nodes{}:
          match args:
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              R.eval_bind(List<&2, A.CypherValue>, A.CypherValue, path_items(value), items => R.eval_ok{A.cypher_list{R.path_nodes(items)}})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_relationships{}:
          match args:
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              R.eval_bind(List<&2, A.CypherValue>, A.CypherValue, path_items(value), items => R.eval_ok{A.cypher_list{R.path_relationships(items)}})
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_length{}:
          match args:
            case [A.cypher_path{items}]:
              R.eval_ok{A.int(R.runtime_list_length(A.CypherValue, R.path_relationships(items)))}
            case [value]:
              maybe_fold(U32, R.CypherEval<A.CypherValue>, R.size_value(value), R.type_error("path, list, or string", value), size => R.eval_ok{A.int(size)})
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
              R.type_error("list of predicate results", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_none{}:
          match args:
            case [A.cypher_list{values}]:
              none_values(values)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              R.type_error("list of predicate results", value)
            case _:
              arity_error(original_name, 1, R.runtime_list_length(A.CypherValue, args))
        case function_single{}:
          match args:
            case [A.cypher_list{values}]:
              single_values(values)
            case [A.cypher_null{}]:
              R.eval_ok{A.cypher_null{}}
            case [value]:
              R.type_error("list of predicate results", value)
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
          apply_unary_function(original_name, args, value => sqrt_value(value))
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
      R.type_error("list of predicate results", value)
    case _:
      arity_error("any", 1, R.runtime_list_length(A.CypherValue, args))

def apply_temporal_namespace_function(
  +name: String,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  temporal_eval(name, T.temporal_namespace(name, args))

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
    case A.cypher_integer{W.W64{hi, lo}}:
      U32.add(U32.mul(lo, 2), U32.add(hi, 1))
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

# --- Structural evaluator ----------------------------------------------------

# What eval_go does with its expression. The recursion itself is the
# continuation; a mode only carries the state of a loop over the expression's
# own items or over a list value.
type CypherEvalMode is Data:
  # evaluates the expression
  eval_expr{}
  # the expression is a list literal or a call holding its remaining items:
  # acc has the item values so far (reversed), last the previous item's result
  eval_items{acc: List<&2, A.CypherValue>, last: R.CypherEval<A.CypherValue>}
  # the expression is a map literal holding its remaining entries; key: last's key
  eval_entries{acc: List<&2, A.CypherMapEntry>, key: String, last: R.CypherEval<A.CypherValue>}
  # the expression is a CASE holding its remaining branches, its input known
  # (None: a CASE without input)
  eval_case{input: Maybe<&2, A.CypherValue>}
  # the expression is a comprehension or a quantifier, the items its list's
  # remaining values: acc has the projections so far (reversed), last the
  # previous value's (None: filtered out by WHERE)
  eval_loop{acc: List<&2, A.CypherValue>, last: R.CypherEval<Maybe<&2, A.CypherValue>>}
  # the expression is a reduce, the items its list's remaining values; last:
  # the accumulator so far
  eval_reduce{last: R.CypherEval<A.CypherValue>}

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
      R.type_error("node", base)

def count_star_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_integer{_}:
      R.eval_ok{value}
    case _:
      R.type_error("integer row count", value)

def predicate_results_value(+value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_list{values}:
      all_values(values)
    case _:
      R.type_error("list of predicate results", value)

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
      R.type_error("list, string, or bytes", base),
      length => finish_slice_sized(base, start, stop, step, length)
    )
  )

# the AND / OR short circuit on a left operand's result; otherwise next
# evaluates the right operand
def binary_left(
  result: R.CypherEval<A.CypherValue>,
  op: A.CypherBinaryOp,
  next: A.CypherValue -> R.CypherEval<A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_bool{True{}}}:
      match op:
        case A.binary_or{}:
          R.eval_ok{A.cypher_bool{True{}}}
        case _:
          next(A.cypher_bool{True{}})
    case R.eval_ok{A.cypher_bool{False{}}}:
      match op:
        case A.binary_and{}:
          R.eval_ok{A.cypher_bool{False{}}}
        case _:
          next(A.cypher_bool{False{}})
    case R.eval_ok{value}:
      next(value)

# a slice bound written in the query, from its value
def slice_bound_result(result: R.CypherEval<A.CypherValue>) -> R.CypherEval<CypherSliceBound>:
  R.eval_bind(A.CypherValue, CypherSliceBound, result, value => slice_bound(value))

# a slice from its base and its three bounds in order: each bound is a thunk,
# so compiled code evaluates it only once everything before it succeeded
def slice_after(
  base: R.CypherEval<A.CypherValue>,
  start: Unit -> R.CypherEval<CypherSliceBound>,
  stop: Unit -> R.CypherEval<CypherSliceBound>,
  step: Unit -> R.CypherEval<CypherSliceBound>
) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(
    A.CypherValue,
    A.CypherValue,
    base,
    b => R.eval_bind(
      CypherSliceBound,
      A.CypherValue,
      start(Unit{}),
      s => R.eval_bind(
        CypherSliceBound,
        A.CypherValue,
        stop(Unit{}),
        t => R.eval_bind(CypherSliceBound, A.CypherValue, step(Unit{}), p => finish_slice_bound(b, s, t, p))
      )
    )
  )

def slice_omitted() -> R.CypherEval<CypherSliceBound>:
  R.eval_ok{slice_bound_omitted{}}

# a CASE branch's verdict: its THEN when it matched, else the next branches
def case_next(
  matches: Bool,
  then: Unit -> R.CypherEval<A.CypherValue>,
  rest: Unit -> R.CypherEval<A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match matches:
    case True{}:
      then(Unit{})
    case False{}:
      rest(Unit{})

# a CASE's input value: known in eval_case, none when the CASE has no input
def case_input_of(mode: CypherEvalMode) -> Maybe<&2, A.CypherValue>:
  match mode:
    case eval_case{input}:
      input
    case _:
      None{}

# the list a comprehension or a quantifier walks (anything else is a type error)
def loop_list(
  result: R.CypherEval<A.CypherValue>,
  next: List<&2, A.CypherValue> -> R.CypherEval<A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_list{items}}:
      next(items)
    case R.eval_ok{value}:
      R.type_error("list", value)

# the list a reduce walks: null for a null list
def reduce_list(
  result: R.CypherEval<A.CypherValue>,
  next: List<&2, A.CypherValue> -> R.CypherEval<A.CypherValue>
) -> R.CypherEval<A.CypherValue>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_list{items}}:
      next(items)
    case R.eval_ok{A.cypher_null{}}:
      R.eval_ok{A.cypher_null{}}
    case R.eval_ok{other}:
      R.type_error("list", other)

# a loop value's projection, kept
def loop_keep(result: R.CypherEval<A.CypherValue>) -> R.CypherEval<Maybe<&2, A.CypherValue>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{Some{value}}

# a WHERE's verdict on a loop value: the projection when true, filtered out
# when false or null
def loop_where(
  result: R.CypherEval<A.CypherValue>,
  projection: Unit -> R.CypherEval<Maybe<&2, A.CypherValue>>
) -> R.CypherEval<Maybe<&2, A.CypherValue>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_bool{True{}}}:
      projection(Unit{})
    case R.eval_ok{A.cypher_bool{False{}}}:
      R.eval_ok{None{}}
    case R.eval_ok{A.cypher_null{}}:
      R.eval_ok{None{}}
    case R.eval_ok{value}:
      R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def loop_push(kept: Maybe<&2, A.CypherValue>, +acc: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match kept:
    case None{}:
      acc
    case Some{value}:
      value <> acc

# a loop's values in order once its last value is done, or the error
def loop_done(
  last: R.CypherEval<Maybe<&2, A.CypherValue>>,
  acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match last:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{kept}:
      R.eval_ok{List.reverse(&2, A.CypherValue, loop_push(kept, acc))}

# a list literal's or a call's item values in order, or the error
def items_done(
  last: R.CypherEval<A.CypherValue>,
  acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match last:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{List.reverse(&2, A.CypherValue, value <> acc)}

# A map literal keeps one entry per key: the last one written, where it is
# written ({a: 1, b: 2, a: 3} is {b: 2, a: 3}), as the formal semantics of
# Francis et al. says and Neo4j does. map_put adds an entry before entries
# already kept, unless they have its key.
def map_put(+entry: A.CypherMapEntry, +entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match entry:
    case A.cypher_map_entry{+key, value}:
      Bool.pick(List<&2, A.CypherMapEntry>, R.map_has(key, entries), entries, A.cypher_map_entry{key, value} <> entries)

def map_last_wins(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match entries:
    case Nil{}:
      Nil{}
    case entry <> rest:
      map_put(entry, map_last_wins(rest))

# a map literal's value once its last entry is done, or the error
def entries_done(
  last: R.CypherEval<A.CypherValue>,
  key: String,
  acc: List<&2, A.CypherMapEntry>
) -> R.CypherEval<A.CypherValue>:
  match last:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{A.cypher_map{map_last_wins(List.reverse(&2, A.CypherMapEntry, A.cypher_map_entry{key, value} <> acc))}}

def call_or_rand(
  rand: Bool,
  +env: List<&2, R.CypherBinding>,
  +name: String,
  +distinct: Bool,
  +args: List<&2, A.CypherValue>,
  +db: R.CypherDatabase
) -> R.CypherEval<A.CypherValue>:
  match rand:
    case True{}:
      R.eval_ok{A.cypher_float{rand_float(rand_hash(env, 0))}}
    case False{}:
      apply_function(name, distinct, args, db)

# The evaluator: a structural recursion, read left to right (expr, turn,
# items). A sub-expression is evaluated by a call on it (expr shrinks); a list
# literal's, a call's, a map literal's and a CASE's own items are walked by
# calls on the same constructor holding fewer of them (expr shrinks); a loop
# over a list value (comprehension, quantifier, reduce) is a tail call on the
# same expression with the rest of the values (items shrinks), entered once
# the list is known by a call with turn 0n (turn shrinks from 1n). Every other
# call passes turn 1n and no items. The first error wins; operands, items and
# loop values go left to right; AND and OR short-circuit on their left operand.
def eval_go(
  expr: A.CypherExpr,
  +turn: Nat,
  items: List<&2, A.CypherValue>,
  +mode: CypherEvalMode,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match expr turn items mode:
    # list literals, calls and map literals: their remaining items
    case A.expr_list{Nil{}} _ _ eval_items{acc, last}:
      R.eval_bind(List<&2, A.CypherValue>, A.CypherValue, items_done(last, acc), values => R.eval_ok{A.cypher_list{values}})
    case A.expr_list{item <> rest} _ _ eval_items{acc, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{value}:
          eval_go(A.expr_list{rest}, 1n, Nil{}, eval_items{value <> acc, eval_go(item, 1n, Nil{}, eval_expr{}, db, env, params)}, db, env, params)
    case A.expr_function{+name, Nil{}, distinct} _ _ eval_items{acc, last}:
      R.eval_bind(List<&2, A.CypherValue>, A.CypherValue, items_done(last, acc), +args => call_or_rand(is_rand_call(name, args), env, name, distinct, args, db))
    case A.expr_function{name, item <> rest, distinct} _ _ eval_items{acc, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{value}:
          eval_go(A.expr_function{name, rest, distinct}, 1n, Nil{}, eval_items{value <> acc, eval_go(item, 1n, Nil{}, eval_expr{}, db, env, params)}, db, env, params)
    case A.expr_map{Nil{}} _ _ eval_entries{acc, key, last}:
      entries_done(last, key, acc)
    case A.expr_map{A.cypher_map_entry_expr{next_key, value_expr} <> rest} _ _ eval_entries{acc, key, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{value}:
          eval_go(A.expr_map{rest}, 1n, Nil{}, eval_entries{A.cypher_map_entry{key, value} <> acc, next_key, eval_go(value_expr, 1n, Nil{}, eval_expr{}, db, env, params)}, db, env, params)

    # comprehensions, quantifiers and reduce: the list's remaining values
    case A.expr_list_comprehension{_, _, _, _} _ Nil{} eval_loop{acc, last}:
      R.eval_bind(List<&2, A.CypherValue>, A.CypherValue, loop_done(last, acc), values => R.eval_ok{A.cypher_list{values}})
    case A.expr_list_comprehension{+variable, list, Some{+where_expr}, +projection} _ item <> rest eval_loop{acc, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{kept}:
          +item_env = R.env_set(variable, item, env)
          eval_go(
            A.expr_list_comprehension{variable, list, Some{where_expr}, projection},
            turn,
            rest,
            eval_loop{
              loop_push(kept, acc),
              loop_where(
                eval_go(where_expr, 1n, Nil{}, eval_expr{}, db, item_env, params),
                _ => loop_keep(eval_go(projection, 1n, Nil{}, eval_expr{}, db, item_env, params))
              )
            },
            db,
            env,
            params
          )
    case A.expr_list_comprehension{+variable, list, None{}, +projection} _ item <> rest eval_loop{acc, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{kept}:
          eval_go(
            A.expr_list_comprehension{variable, list, None{}, projection},
            turn,
            rest,
            eval_loop{loop_push(kept, acc), loop_keep(eval_go(projection, 1n, Nil{}, eval_expr{}, db, R.env_set(variable, item, env), params))},
            db,
            env,
            params
          )
    # a quantifier is its function (none, all, any, single) over the list of
    # its predicate's values
    case A.expr_quantifier{kind, _, _, _} _ Nil{} eval_loop{acc, last}:
      R.eval_bind(
        List<&2, A.CypherValue>,
        A.CypherValue,
        loop_done(last, acc),
        values => apply_function(quantifier_function_name(kind), False{}, [A.cypher_list{values}], db)
      )
    case A.expr_quantifier{kind, +variable, list, +where_expr} _ item <> rest eval_loop{acc, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{kept}:
          eval_go(
            A.expr_quantifier{kind, variable, list, where_expr},
            turn,
            rest,
            eval_loop{loop_push(kept, acc), loop_keep(eval_go(where_expr, 1n, Nil{}, eval_expr{}, db, R.env_set(variable, item, env), params))},
            db,
            env,
            params
          )
    case A.expr_reduce{_, _, _, _, _} _ Nil{} eval_reduce{last}:
      last
    case A.expr_reduce{+accumulator, init, +variable, list, +expression} _ item <> rest eval_reduce{last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{value}:
          eval_go(
            A.expr_reduce{accumulator, init, variable, list, expression},
            turn,
            rest,
            eval_reduce{eval_go(expression, 1n, Nil{}, eval_expr{}, db, R.env_set(variable, item, R.env_set(accumulator, value, env)), params)},
            db,
            env,
            params
          )

    # CASE: with an input, the input first; then the branches in order
    case A.expr_case{Some{input}, Nil{}, Some{fallback}} _ _ eval_expr{}:
      R.eval_bind(A.CypherValue, A.CypherValue, eval_go(input, 1n, Nil{}, eval_expr{}, db, env, params), _ => eval_go(fallback, 1n, Nil{}, eval_expr{}, db, env, params))
    case A.expr_case{Some{input}, Nil{}, None{}} _ _ eval_expr{}:
      R.eval_bind(A.CypherValue, A.CypherValue, eval_go(input, 1n, Nil{}, eval_expr{}, db, env, params), _ => R.eval_ok{A.cypher_null{}})
    case A.expr_case{Some{+input}, A.cypher_case_branch{_, when, then} <> rest, fallback} _ _ eval_expr{}:
      R.eval_bind(
        A.CypherValue,
        A.CypherValue,
        eval_go(input, 1n, Nil{}, eval_expr{}, db, env, params),
        +value => R.eval_bind(
          A.CypherValue,
          A.CypherValue,
          eval_go(when, 1n, Nil{}, eval_expr{}, db, env, params),
          +when_value => R.eval_bind(
            Bool,
            A.CypherValue,
            case_matches(Some{value}, when_value),
            matches => case_next(
              matches,
              _ => eval_go(then, 1n, Nil{}, eval_expr{}, db, env, params),
              _ => eval_go(A.expr_case{Some{input}, rest, fallback}, 1n, Nil{}, eval_case{Some{value}}, db, env, params)
            )
          )
        )
      )
    case A.expr_case{_, Nil{}, Some{fallback}} _ _ _:
      eval_go(fallback, 1n, Nil{}, eval_expr{}, db, env, params)
    case A.expr_case{_, Nil{}, None{}} _ _ _:
      R.eval_ok{A.cypher_null{}}
    case A.expr_case{input, A.cypher_case_branch{_, when, then} <> rest, fallback} _ _ _:
      +input_value = case_input_of(mode)
      R.eval_bind(
        A.CypherValue,
        A.CypherValue,
        eval_go(when, 1n, Nil{}, eval_expr{}, db, env, params),
        +when_value => R.eval_bind(
          Bool,
          A.CypherValue,
          case_matches(input_value, when_value),
          matches => case_next(
            matches,
            _ => eval_go(then, 1n, Nil{}, eval_expr{}, db, env, params),
            _ => eval_go(A.expr_case{input, rest, fallback}, 1n, Nil{}, eval_case{input_value}, db, env, params)
          )
        )
      )

    # slices: the base, then each bound written in the query
    case A.expr_slice{base, None{}, None{}, None{}} _ _ _:
      slice_after(eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params), _ => slice_omitted(), _ => slice_omitted(), _ => slice_omitted())
    case A.expr_slice{base, Some{start}, None{}, None{}} _ _ _:
      slice_after(
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        _ => slice_bound_result(eval_go(start, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_omitted(),
        _ => slice_omitted()
      )
    case A.expr_slice{base, None{}, Some{stop}, None{}} _ _ _:
      slice_after(
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        _ => slice_omitted(),
        _ => slice_bound_result(eval_go(stop, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_omitted()
      )
    case A.expr_slice{base, Some{start}, Some{stop}, None{}} _ _ _:
      slice_after(
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        _ => slice_bound_result(eval_go(start, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_bound_result(eval_go(stop, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_omitted()
      )
    case A.expr_slice{base, None{}, None{}, Some{step}} _ _ _:
      slice_after(
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        _ => slice_omitted(),
        _ => slice_omitted(),
        _ => slice_bound_result(eval_go(step, 1n, Nil{}, eval_expr{}, db, env, params))
      )
    case A.expr_slice{base, Some{start}, None{}, Some{step}} _ _ _:
      slice_after(
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        _ => slice_bound_result(eval_go(start, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_omitted(),
        _ => slice_bound_result(eval_go(step, 1n, Nil{}, eval_expr{}, db, env, params))
      )
    case A.expr_slice{base, None{}, Some{stop}, Some{step}} _ _ _:
      slice_after(
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        _ => slice_omitted(),
        _ => slice_bound_result(eval_go(stop, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_bound_result(eval_go(step, 1n, Nil{}, eval_expr{}, db, env, params))
      )
    case A.expr_slice{base, Some{start}, Some{stop}, Some{step}} _ _ _:
      slice_after(
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        _ => slice_bound_result(eval_go(start, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_bound_result(eval_go(stop, 1n, Nil{}, eval_expr{}, db, env, params)),
        _ => slice_bound_result(eval_go(step, 1n, Nil{}, eval_expr{}, db, env, params))
      )

    # starting a walk: the first item, or the list a loop walks
    case A.expr_function{+name, Nil{}, +distinct} _ _ eval_expr{}:
      call_or_rand(is_rand_call(name, Nil{}), env, name, distinct, Nil{}, db)
    case A.expr_function{name, item <> rest, distinct} _ _ eval_expr{}:
      eval_go(A.expr_function{name, rest, distinct}, 1n, Nil{}, eval_items{Nil{}, eval_go(item, 1n, Nil{}, eval_expr{}, db, env, params)}, db, env, params)
    case A.expr_list{Nil{}} _ _ eval_expr{}:
      R.eval_ok{A.cypher_list{Nil{}}}
    case A.expr_list{item <> rest} _ _ eval_expr{}:
      eval_go(A.expr_list{rest}, 1n, Nil{}, eval_items{Nil{}, eval_go(item, 1n, Nil{}, eval_expr{}, db, env, params)}, db, env, params)
    case A.expr_map{Nil{}} _ _ eval_expr{}:
      R.eval_ok{A.cypher_map{Nil{}}}
    case A.expr_map{A.cypher_map_entry_expr{key, value_expr} <> rest} _ _ eval_expr{}:
      eval_go(A.expr_map{rest}, 1n, Nil{}, eval_entries{Nil{}, key, eval_go(value_expr, 1n, Nil{}, eval_expr{}, db, env, params)}, db, env, params)
    case A.expr_list_comprehension{variable, +list, where_expr, projection} 1n+loop_turn _ eval_expr{}:
      loop_list(
        eval_go(list, 1n, Nil{}, eval_expr{}, db, env, params),
        values => eval_go(A.expr_list_comprehension{variable, list, where_expr, projection}, loop_turn, values, eval_loop{Nil{}, R.eval_ok{None{}}}, db, env, params)
      )
    case A.expr_quantifier{kind, variable, +list, where_expr} 1n+loop_turn _ eval_expr{}:
      loop_list(
        eval_go(list, 1n, Nil{}, eval_expr{}, db, env, params),
        values => eval_go(A.expr_quantifier{kind, variable, list, where_expr}, loop_turn, values, eval_loop{Nil{}, R.eval_ok{None{}}}, db, env, params)
      )
    # reduce(accumulator = init, variable IN list | expression): null for a null list
    case A.expr_reduce{accumulator, +init, variable, +list, expression} 1n+loop_turn _ eval_expr{}:
      R.eval_bind(
        A.CypherValue,
        A.CypherValue,
        eval_go(init, 1n, Nil{}, eval_expr{}, db, env, params),
        value => reduce_list(
          eval_go(list, 1n, Nil{}, eval_expr{}, db, env, params),
          values => eval_go(A.expr_reduce{accumulator, init, variable, list, expression}, loop_turn, values, eval_reduce{R.eval_ok{value}}, db, env, params)
        )
      )

    # the rest evaluate their operands, then the operation
    case A.expr_literal{value} _ _ _:
      R.eval_ok{value}
    case A.expr_variable{+name} _ _ _:
      maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.env_get(name, env), R.eval_error{R.runtime_unbound_variable{name}}, value => R.eval_ok{value})
    case A.expr_parameter{+name} _ _ _:
      maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, R.env_get(name, params), R.eval_error{R.runtime_missing_parameter{name}}, value => R.eval_ok{value})
    case A.expr_property{base, name} _ _ _:
      R.eval_bind(A.CypherValue, A.CypherValue, eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params), value => property_value(value, name))
    case A.expr_label_test{base, label} _ _ _:
      R.eval_bind(A.CypherValue, A.CypherValue, eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params), value => apply_label_test(value, label))
    case A.expr_index{base, index} _ _ _:
      R.eval_bind(
        A.CypherValue,
        A.CypherValue,
        eval_go(base, 1n, Nil{}, eval_expr{}, db, env, params),
        base_value => R.eval_bind(A.CypherValue, A.CypherValue, eval_go(index, 1n, Nil{}, eval_expr{}, db, env, params), index_value => apply_index(index_value, base_value))
      )
    case A.expr_unary{op, arg} _ _ _:
      R.eval_bind(A.CypherValue, A.CypherValue, eval_go(arg, 1n, Nil{}, eval_expr{}, db, env, params), value => apply_unary(op, value))
    case A.expr_binary{A.binary_is_null{}, left, _} _ _ _:
      R.eval_bind(A.CypherValue, A.CypherValue, eval_go(left, 1n, Nil{}, eval_expr{}, db, env, params), value => R.eval_ok{A.cypher_bool{is_null(value)}})
    case A.expr_binary{A.binary_is_not_null{}, left, _} _ _ _:
      R.eval_bind(A.CypherValue, A.CypherValue, eval_go(left, 1n, Nil{}, eval_expr{}, db, env, params), value => R.eval_ok{A.cypher_bool{Bool.not(is_null(value))}})
    case A.expr_binary{+op, left, right} _ _ _:
      binary_left(
        eval_go(left, 1n, Nil{}, eval_expr{}, db, env, params),
        op,
        left_value => R.eval_bind(A.CypherValue, A.CypherValue, eval_go(right, 1n, Nil{}, eval_expr{}, db, env, params), right_value => apply_binary(op, left_value, right_value))
      )
    case A.expr_pattern{_} _ _ _:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case A.expr_exists{_} _ _ _:
      R.eval_error{R.runtime_unsupported_pattern{}}
    # evaluated in QueryEval (PatternExprEval.eval_expression with its hook)
    case A.expr_exists_subquery{_} _ _ _:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case A.expr_count_subquery{_} _ _ _:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case A.expr_pattern_comprehension{_, _, _, _} _ _ _:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case A.expr_count_star{} _ _ _:
      maybe_fold(
        A.CypherValue,
        R.CypherEval<A.CypherValue>,
        R.env_get(count_star_name(), env),
        R.eval_error{R.runtime_unbound_variable{count_star_name()}},
        value => count_star_value(value)
      )
    case A.expr_star{} _ _ _:
      R.eval_error{R.runtime_star_projection{}}
    case A.expr_all{} _ _ _:
      maybe_fold(
        A.CypherValue,
        R.CypherEval<A.CypherValue>,
        R.env_get(predicate_results_name(), env),
        R.eval_error{R.runtime_unbound_variable{predicate_results_name()}},
        value => predicate_results_value(value)
      )
    # no call reaches these (a loop's start with turn 0n, a mode on the wrong expression)
    case _ _ _ _:
      R.eval_error{R.runtime_unsupported_expression{}}

# --- Public evaluation entry points -----------------------------------------

def eval(
  expr: A.CypherExpr,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  eval_go(expr, 1n, Nil{}, eval_expr{}, db, env, params)

# a pattern's property map with every entry kept, a repeated key too: MATCH
# requires each of them, so {id: 1, id: 2} matches nothing (as in Neo4j),
# while CREATE and SET keep the last (a map literal's value)
def property_values(items: List<&2, A.CypherMapEntryExpr>) -> List<&2, A.CypherExpr>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry_expr{_, value} <> rest:
      value <> property_values(rest)

def property_entries(items: List<&2, A.CypherMapEntryExpr>, values: List<&2, A.CypherValue>) -> List<&2, A.CypherMapEntry>:
  match items values:
    case A.cypher_map_entry_expr{key, _} <> rest value <> more:
      A.cypher_map_entry{key, value} <> property_entries(rest, more)
    case _ _:
      Nil{}

def property_list(+items: List<&2, A.CypherMapEntryExpr>, value: A.CypherValue) -> R.CypherEval<A.CypherValue>:
  match value:
    case A.cypher_list{values}:
      R.eval_ok{A.cypher_map{property_entries(items, values)}}
    case _:
      R.eval_error{R.runtime_unsupported_expression{}}

def eval_properties(
  expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match expr:
    case A.expr_map{+items}:
      R.eval_bind(A.CypherValue, A.CypherValue, eval(A.expr_list{property_values(items)}, db, env, params), value => property_list(items, value))
    case +other:
      eval(other, db, env, params)

def eval_default(
  expr: A.CypherExpr,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  eval(expr, db, env, params)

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
  +expr: A.CypherExpr,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case env <> rest:
      eval_fold(
        A.CypherValue,
        R.CypherEval<List<&2, A.CypherValue>>,
        eval(expr, db, env, params),
        +error =>
          Bool.pick(
            R.CypherEval<List<&2, A.CypherValue>>,
            Bool.and(env_is_empty(env), error_is_unbound(error)),
            eval_rows_go(expr, rest, db, params, acc),
            R.eval_error{error}
          ),
        value => eval_rows_go(expr, rest, db, params, value <> acc)
      )

def eval_rows(
  expr: A.CypherExpr,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  eval_rows_go(expr, rows, db, params, Nil{})

def eval_percentile_rows(
  +name: String,
  +distinct: Bool,
  +argument: Maybe<&2, A.CypherExpr>,
  +percentile: FL.F64,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match argument:
    case None{}:
      arity_error(name, 2, 0)
    case Some{expr}:
      R.eval_bind(
        List<&2, A.CypherValue>,
        A.CypherValue,
        eval_rows(expr, source_rows, db, params),
        values => eval_percentile_values(name, distinct, values, percentile)
      )

def eval_percentile(
  +name: String,
  +distinct: Bool,
  +argument: Maybe<&2, A.CypherExpr>,
  +percentile_value: A.CypherValue,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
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
          eval_percentile_rows(normalized, distinct, argument, percentile, source_rows, db, params),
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
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match argument:
    case None{}:
      Bool.pick(R.CypherEval<A.CypherValue>, String.eq(normalized, "count"), R.eval_ok{A.int(R.runtime_list_length(List<&2, R.CypherBinding>, rows))}, R.eval_error{R.runtime_function_arity{name, 1, 0}})
    case Some{expr}:
      R.eval_bind(
        List<&2, A.CypherValue>,
        A.CypherValue,
        eval_rows(expr, rows, db, params),
        values => aggregate_values(normalized, distinct, values)
      )

def eval_aggregate(
  +name: String,
  distinct: Bool,
  argument: Maybe<&2, A.CypherExpr>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  +normalized = String.to_lower(name)
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    Bool.not(is_aggregate(normalized)),
    R.eval_error{R.runtime_invalid_aggregate{name}},
    aggregate_rows(normalized, name, distinct, argument, rows, db, params)
  )

# --- Evaluation laws ---------------------------------------------------------

# The laws below are intentionally concrete and closed: they exercise the full
# AST state machine while keeping proof search small and deterministic.

def integer(+number: U32) -> A.CypherValue:
  A.int(number)

def int_expr(+number: U32) -> A.CypherExpr:
  A.expr_literal{A.int(number)}

def call(+name: String, +args: List<&2, A.CypherExpr>) -> A.CypherExpr:
  A.expr_function{name, args, False{}}

def check(+expr: A.CypherExpr) -> R.CypherEval<A.CypherValue>:
  eval_default(expr, R.empty_database(), Nil{}, Nil{})

def sample_runtime_node() -> A.CypherNodeValue:
  A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}
