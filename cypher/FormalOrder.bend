# The meaning of <, <=, > and >= on values. Sources: the TCK (Comparison2,
# Comparison3, Temporal7), CIP2016-06-14 ("Comparability and equality"; below,
# the CIP), and the paper "Formal Semantics of the Language Cypher" (Francis et
# al., arXiv:1802.09984v2), section 6.1, whose rules (null against anything,
# integers, strings in lexicographic order) are these.
#
# One function says how two values stand; the four operators read it. This is
# the CIP's table of operators (a <= b is a < b or a = b, a > b is b < a, a >= b
# is b < a or a = b), with its exception for NaN.
#
# Undefined (None{}), because the CIP leaves it to implementations: the order
# of two nodes, of two relationships and so of two paths ("an implementation
# specific internal total order"), of two maps without nulls ("unspecified and
# left to implementations"), of two byte strings and of two points ("additional,
# non-canonical types").
import Base
import ./Ast.bend as A
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Temporal.bend as T
import ./Outcome.bend as O

type Standing is Data:
  before{}
  same{}
  after{}
  # numbers, one of them NaN: every comparison is false
  unordered{}
  # every comparison is null
  incomparable{}

def standing(c: Cmp) -> Standing:
  match c:
    case LT{}:
      before{}
    case EQ{}:
      same{}
    case GT{}:
      after{}

# a comparison of numbers, unless one of them is NaN
def of_numbers(nan: Bool, c: Cmp) -> Standing:
  match nan:
    case True{}:
      unordered{}
    case False{}:
      standing(c)

# x and y as floats
def float_cmp(+x: FL.F64, +y: FL.F64) -> Cmp:
  Bool.pick(Cmp, FL.lt(x, y), LT{}, Bool.pick(Cmp, FL.eq(x, y), EQ{}, GT{}))

# strings: by code point, from the start; a string is after its prefixes
def text_order(x: String, y: String) -> Standing:
  match x y:
    case SNil{} SNil{}:
      same{}
    case SNil{} SCon{_, _}:
      before{}
    case SCon{_, _} SNil{}:
      after{}
    case SCon{+c, xs} SCon{+d, ys}:
      Bool.pick(Standing, U32.is_lt(Char.to_u32(c), Char.to_u32(d)), before{}, Bool.pick(Standing, Char.is_eq(c, d), text_order(xs, ys), after{}))

def temporal_order(c: Maybe<&2, Cmp>) -> Standing:
  match c:
    case None{}:
      incomparable{}
    case Some{order}:
      standing(order)

def has_null(entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case A.cypher_map_entry{_, A.cypher_null{}} <> _:
      True{}
    case _ <> rest:
      has_null(rest)

# dictionary order: the first elements decide, unless they are the same
def then(first: Maybe<&2, Standing>, rest: Maybe<&2, Standing>) -> Maybe<&2, Standing>:
  match first:
    case Some{same{}}:
      rest
    case _:
      first

def stand(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, Standing>:
  match a b:
    # null is incomparable with any value, null too
    case A.cypher_null{} _:
      Some{incomparable{}}
    case _ A.cypher_null{}:
      Some{incomparable{}}
    # numbers: as numbers, across the two types (Comparison2 [3], [5], [6])
    case A.cypher_integer{x} A.cypher_integer{y}:
      Some{standing(W.i64_cmp(x, y))}
    case A.cypher_float{+x} A.cypher_float{+y}:
      Some{of_numbers(Bool.or(FL.is_nan(x), FL.is_nan(y)), float_cmp(x, y))}
    case A.cypher_integer{x} A.cypher_float{+y}:
      Some{of_numbers(FL.is_nan(y), FL.i64_cmp_f64(x, y))}
    case A.cypher_float{+x} A.cypher_integer{y}:
      Some{of_numbers(FL.is_nan(x), FL.f64_cmp_i64(x, y))}
    # false is less than true
    case A.cypher_bool{False{}} A.cypher_bool{True{}}:
      Some{before{}}
    case A.cypher_bool{True{}} A.cypher_bool{False{}}:
      Some{after{}}
    case A.cypher_bool{_} A.cypher_bool{_}:
      Some{same{}}
    case A.cypher_string{x} A.cypher_string{y}:
      Some{text_order(x, y)}
    # instants of one type: before and after in time (Temporal7). Two durations
    # are incomparable
    case A.cypher_date{_} A.cypher_date{_}:
      Some{temporal_order(T.temporal_order(False{}, a, b))}
    case A.cypher_time{_, _} A.cypher_time{_, _}:
      Some{temporal_order(T.temporal_order(False{}, a, b))}
    case A.cypher_local_time{_} A.cypher_local_time{_}:
      Some{temporal_order(T.temporal_order(False{}, a, b))}
    case A.cypher_local_datetime{_, _} A.cypher_local_datetime{_, _}:
      Some{temporal_order(T.temporal_order(False{}, a, b))}
    case A.cypher_datetime{_, _, _, _} A.cypher_datetime{_, _, _, _}:
      Some{temporal_order(T.temporal_order(False{}, a, b))}
    # lists: dictionary order; an element missing in the shorter list is less
    # than any value, null too (Comparison2 [4])
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      Some{same{}}
    case A.cypher_list{Nil{}} A.cypher_list{_ <> _}:
      Some{before{}}
    case A.cypher_list{_ <> _} A.cypher_list{Nil{}}:
      Some{after{}}
    case A.cypher_list{x <> xs} A.cypher_list{y <> ys}:
      then(stand(x, y), stand(A.cypher_list{xs}, A.cypher_list{ys}))
    # a map with a null value is incomparable
    case A.cypher_map{xs} A.cypher_map{ys}:
      Bool.pick(Maybe<&2, Standing>, Bool.or(has_null(xs), has_null(ys)), Some{incomparable{}}, None{})
    case A.cypher_node{_} A.cypher_node{_}:
      None{}
    case A.cypher_relationship{_} A.cypher_relationship{_}:
      None{}
    case A.cypher_path{_} A.cypher_path{_}:
      None{}
    case A.cypher_bytes{_} A.cypher_bytes{_}:
      None{}
    case A.cypher_point{_} A.cypher_point{_}:
      None{}
    # values of different types are incomparable (Comparison2 [3])
    case _ _:
      Some{incomparable{}}

# --- the operators ----------------------------------------------------------------

def read(m: Maybe<&2, Standing>, if_before: Bool, if_same: Bool, if_after: Bool) -> O.Outcome:
  match m:
    case None{}:
      O.undefined{}
    case Some{before{}}:
      O.gives{A.cypher_bool{if_before}}
    case Some{same{}}:
      O.gives{A.cypher_bool{if_same}}
    case Some{after{}}:
      O.gives{A.cypher_bool{if_after}}
    case Some{unordered{}}:
      O.gives{A.cypher_bool{False{}}}
    case Some{incomparable{}}:
      O.gives{A.cypher_null{}}

def v_lt(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  read(stand(a, b), True{}, False{}, False{})

def v_le(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  read(stand(a, b), True{}, True{}, False{})

def v_gt(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  read(stand(a, b), False{}, False{}, True{})

def v_ge(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  read(stand(a, b), False{}, True{}, True{})
