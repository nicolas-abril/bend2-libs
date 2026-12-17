# The meaning of Cypher's functions on values: f(args) for the values args of
# its arguments. Sources: openCypher 9, "Functions"; the TCK (named at each
# function); Neo4j's manual where they say nothing.
#
# A function is called by its name in any case (openCypher 9). The functions
# defined here are known(name)'s; Formal.bend takes the evaluator's own
# definition (ExprEval.apply_function) as the meaning of every other one, and
# lists them. The wrong number of arguments is an ArgumentError (the TCK
# refuses it before running: SyntaxError, InvalidNumberOfArguments). On null,
# each of these is null; on a value of a type it does not take, a TypeError.
import Base
import ./Ast.bend as A
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Temporal.bend as T
import ./Outcome.bend as O

type Function is Data:
  f_size{}
  f_head{}
  f_last{}
  f_tail{}
  f_keys{}
  f_labels{}
  f_type{}
  f_coalesce{}
  f_nodes{}
  f_relationships{}
  f_length{}
  f_abs{}
  f_sign{}
  f_to_boolean{}
  f_to_lower{}
  f_reverse{}
  f_to_string{}

# the function of a name in lower case
def known(+lower: String) -> Maybe<&2, Function>:
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "size"), Some{f_size{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "head"), Some{f_head{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "last"), Some{f_last{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "tail"), Some{f_tail{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "keys"), Some{f_keys{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "labels"), Some{f_labels{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "type"), Some{f_type{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "coalesce"), Some{f_coalesce{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "nodes"), Some{f_nodes{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "relationships"), Some{f_relationships{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "length"), Some{f_length{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "abs"), Some{f_abs{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "sign"), Some{f_sign{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "toboolean"), Some{f_to_boolean{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "tolower"), Some{f_to_lower{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "reverse"), Some{f_reverse{}},
  Bool.pick(Maybe<&2, Function>, String.eq(lower, "tostring"), Some{f_to_string{}}, None{})))))))))))))))))

def wrong_number() -> O.Outcome:
  O.fails{"ArgumentError"}

# --- Lists and paths ----------------------------------------------------------------

def count(ws: List<&2, A.CypherValue>) -> U32:
  match ws:
    case Nil{}:
      0
    case _ <> rest:
      U32.add(1, count(rest))

def final(ws: List<&2, A.CypherValue>) -> A.CypherValue:
  match ws:
    case Nil{}:
      A.cypher_null{}
    case [w]:
      w
    case _ <> rest:
      final(rest)

def strings(xs: List<&2, String>) -> List<&2, A.CypherValue>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      A.cypher_string{x} <> strings(rest)

def key_strings(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherValue>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry{k, _} <> rest:
      A.cypher_string{k} <> key_strings(rest)

# a path is its nodes and relationships, in order
def path_nodes(ws: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match ws:
    case Nil{}:
      Nil{}
    case A.cypher_node{n} <> rest:
      A.cypher_node{n} <> path_nodes(rest)
    case _ <> rest:
      path_nodes(rest)

def path_relationships(ws: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match ws:
    case Nil{}:
      Nil{}
    case A.cypher_relationship{r} <> rest:
      A.cypher_relationship{r} <> path_relationships(rest)
    case _ <> rest:
      path_relationships(rest)

# an entity deleted earlier in the query has no labels and properties to read
# (Return2 [15], [16]: EntityNotFound)
def alive(id: String, value: A.CypherValue) -> O.Outcome:
  Bool.pick(O.Outcome, String.starts_with(id, "deleted:"), O.fails{"EntityNotFound"}, O.gives{value})

# coalesce: the first value that is not null, else null (openCypher 9)
def first_value(args: List<&2, A.CypherValue>) -> A.CypherValue:
  match args:
    case Nil{}:
      A.cypher_null{}
    case A.cypher_null{} <> rest:
      first_value(rest)
    case w <> _:
      w

# --- Numbers --------------------------------------------------------------------

# -n, which the least integer has not (an ArithmeticError)
def negated(n: Maybe<&2, W.W64>) -> O.Outcome:
  match n:
    case None{}:
      O.fails{"ArithmeticError"}
    case Some{x}:
      O.gives{A.cypher_integer{x}}

def sign_of(c: Cmp) -> A.CypherValue:
  match c:
    case LT{}:
      A.cypher_integer{W.i64_neg(W.W64{0, 1})}
    case EQ{}:
      A.cypher_integer{W.W64{0, 0}}
    case GT{}:
      A.cypher_integer{W.W64{0, 1}}

# a float's sign: -1, 0 or 1 (0 for NaN, as in Neo4j)
def float_sign(+x: FL.F64) -> A.CypherValue:
  Bool.pick(A.CypherValue, FL.lt(x, FL.F64{0, 0}), sign_of(LT{}), Bool.pick(A.CypherValue, FL.gt(x, FL.F64{0, 0}), sign_of(GT{}), sign_of(EQ{})))

# --- Text -------------------------------------------------------------------------

# toBoolean of a string: 'true' or 'false', in any case and with spaces around;
# null for any other (TypeConversion1 [2], [4])
def text_truth(+lower: String) -> A.CypherValue:
  Bool.pick(A.CypherValue, String.eq(lower, "true"), A.cypher_bool{True{}}, Bool.pick(A.CypherValue, String.eq(lower, "false"), A.cypher_bool{False{}}, A.cypher_null{}))

# a temporal value's text (still the evaluator's: Temporal.show_temporal)
def shown(text: Maybe<&2, String>) -> O.Outcome:
  match text:
    case None{}:
      O.undefined{}
    case Some{t}:
      O.gives{A.cypher_string{t}}

# --- f(a) -------------------------------------------------------------------------------

def one(f: Function, +a: A.CypherValue) -> O.Outcome:
  match f a:
    # size(): of a list, its number of items; of a string, of characters (List4
    # [1] to [4]; a path is refused, [5])
    case f_size{} A.cypher_list{ws}:
      O.gives{A.cypher_integer{W.W64{0, count(ws)}}}
    case f_size{} A.cypher_string{s}:
      O.gives{A.cypher_integer{W.W64{0, U32.from_nat(String.length(s))}}}
    # head(), last(): the first, the last item; null on an empty list (openCypher 9)
    case f_head{} A.cypher_list{Nil{}}:
      O.gives{A.cypher_null{}}
    case f_head{} A.cypher_list{w <> _}:
      O.gives{w}
    case f_last{} A.cypher_list{ws}:
      O.gives{final(ws)}
    # tail(): all but the first
    case f_tail{} A.cypher_list{Nil{}}:
      O.gives{A.cypher_list{Nil{}}}
    case f_tail{} A.cypher_list{_ <> ws}:
      O.gives{A.cypher_list{ws}}
    # keys(): of a map, a node, a relationship (Map3, Graph9)
    case f_keys{} A.cypher_map{entries}:
      O.gives{A.cypher_list{key_strings(entries)}}
    case f_keys{} A.cypher_node{A.cypher_node_value{id, _, properties}}:
      alive(id, A.cypher_list{key_strings(properties)})
    case f_keys{} A.cypher_relationship{A.cypher_relationship_value{id, _, _, _, properties}}:
      alive(id, A.cypher_list{key_strings(properties)})
    # labels() of a node; type() of a relationship (Graph3, Graph4)
    case f_labels{} A.cypher_node{A.cypher_node_value{id, labels, _}}:
      alive(id, A.cypher_list{strings(labels)})
    case f_type{} A.cypher_relationship{A.cypher_relationship_value{_, kind, _, _, _}}:
      O.gives{A.cypher_string{kind}}
    # nodes(), relationships(), length() of a path (Path1 to Path3)
    case f_nodes{} A.cypher_path{ws}:
      O.gives{A.cypher_list{path_nodes(ws)}}
    case f_relationships{} A.cypher_path{ws}:
      O.gives{A.cypher_list{path_relationships(ws)}}
    case f_length{} A.cypher_path{ws}:
      O.gives{A.cypher_integer{W.W64{0, count(path_relationships(ws))}}}
    # abs(), sign() (Mathematical2)
    case f_abs{} A.cypher_integer{+n}:
      Bool.pick(O.Outcome, W.i64_is_neg(n), negated(W.i64_sub_checked(W.W64{0, 0}, n)), O.gives{A.cypher_integer{n}})
    case f_abs{} A.cypher_float{x}:
      O.gives{A.cypher_float{FL.abs(x)}}
    case f_sign{} A.cypher_integer{n}:
      O.gives{sign_of(W.i64_cmp(n, W.W64{0, 0}))}
    case f_sign{} A.cypher_float{x}:
      O.gives{float_sign(x)}
    # toBoolean() (TypeConversion1); of an integer, whether it is not 0 (Neo4j:
    # TypeConversion1 [5] refuses floats, lists, maps and graph values only)
    case f_to_boolean{} A.cypher_bool{b}:
      O.gives{A.cypher_bool{b}}
    case f_to_boolean{} A.cypher_string{s}:
      O.gives{text_truth(String.to_lower(String.trim(s)))}
    case f_to_boolean{} A.cypher_integer{n}:
      O.gives{A.cypher_bool{Bool.not(W.w_is_zero(n))}}
    case f_to_lower{} A.cypher_string{s}:
      O.gives{A.cypher_string{String.to_lower(s)}}
    # reverse(): the items, or the characters, in the other order
    case f_reverse{} A.cypher_list{ws}:
      O.gives{A.cypher_list{List.reverse(&2, A.CypherValue, ws)}}
    case f_reverse{} A.cypher_string{s}:
      O.gives{A.cypher_string{String.reverse(s)}}
    # toString() (TypeConversion4): a number's, a truth value's text; a string
    case f_to_string{} A.cypher_integer{n}:
      O.gives{A.cypher_string{W.i64_show(n)}}
    case f_to_string{} A.cypher_float{x}:
      O.gives{A.cypher_string{FL.show(x)}}
    case f_to_string{} A.cypher_string{s}:
      O.gives{A.cypher_string{s}}
    case f_to_string{} A.cypher_bool{True{}}:
      O.gives{A.cypher_string{"true"}}
    case f_to_string{} A.cypher_bool{False{}}:
      O.gives{A.cypher_string{"false"}}
    case f_to_string{} A.cypher_date{_}:
      shown(T.show_temporal(a))
    case f_to_string{} A.cypher_time{_, _}:
      shown(T.show_temporal(a))
    case f_to_string{} A.cypher_local_time{_}:
      shown(T.show_temporal(a))
    case f_to_string{} A.cypher_local_datetime{_, _}:
      shown(T.show_temporal(a))
    case f_to_string{} A.cypher_datetime{_, _, _, _}:
      shown(T.show_temporal(a))
    case f_to_string{} A.cypher_duration{_}:
      shown(T.show_temporal(a))
    case f_to_string{} A.cypher_point{_}:
      O.undefined{}
    case _ A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case _ _:
      O.type_error()

def coalesce(args: List<&2, A.CypherValue>) -> O.Outcome:
  match args:
    case Nil{}:
      wrong_number()
    case _ <> _:
      O.gives{first_value(args)}

def of_one(f: Function, args: List<&2, A.CypherValue>) -> O.Outcome:
  match args:
    case a <> Nil{}:
      one(f, a)
    case _:
      wrong_number()

def apply(f: Function, args: List<&2, A.CypherValue>) -> O.Outcome:
  match f:
    case f_coalesce{}:
      coalesce(args)
    case _:
      of_one(f, args)
