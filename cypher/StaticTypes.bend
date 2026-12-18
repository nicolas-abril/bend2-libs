# The static types of Cypher expressions and the tables about them: what the
# type of a literal, an operation or a call is, given its operands' types.
# This is data, read by the static check (Semantic.bend) and by the rules the
# check is proved against (SpecStatic.bend).
#
# A static type says what a value can be, as far as the query's text tells:
# - `st_any` (and `st_value`) say nothing, so a table refuses an operand only
#   when it is certainly of a wrong type (openCypher 9: types are checked at
#   run time where they are not known before);
# - null is a value of every type.
# None{} in a table means "no such operation": the error InvalidArgumentType.
import Base
import ./Ast.bend as A
import ./ExprEval.bend as E

type SType is Data:
  st_any{}
  st_null{}
  st_bool{}
  st_int{}
  st_float{}
  st_string{}
  st_list{elem: SType}
  st_map{}
  st_node{}
  st_rel{}
  st_path{}
  # a property's value: unknown, but never a node, relationship or path (none
  # can be stored), so it cannot be matched as one; else as st_any
  st_value{}

# a scope: the names in it, the innermost first, each with its type
type SVar is Data:
  svar{name: String, ty: SType}

# whether an aggregation may stand here: no (a WHERE, a comprehension), yes (a
# projection), or no because this is inside one
type SAgg is Data:
  sagg_forbidden{}
  sagg_allowed{}
  sagg_inside{}

def Scope() -> Data:
  List<&2, SVar>

def scope_get(+name: String, scope: List<&2, SVar>) -> Maybe<&2, SType>:
  match scope:
    case Nil{}:
      None{}
    case svar{key, +ty} <> rest:
      Bool.pick(Maybe<&2, SType>, String.eq(key, name), Some{ty}, scope_get(name, rest))

def st_tag(+t: SType) -> U32:
  match t:
    case st_any{}: 0
    case st_null{}: 1
    case st_bool{}: 2
    case st_int{}: 3
    case st_float{}: 4
    case st_string{}: 5
    case st_list{_}: 6
    case st_map{}: 7
    case st_node{}: 8
    case st_rel{}: 9
    case st_path{}: 10
    case st_value{}: 0

def st_is_value(+t: SType) -> Bool:
  match t:
    case st_value{}: True{}
    case _: False{}

# --- Scopes ------------------------------------------------------------------------

# the name is bound to a value of the type
def bind(+x: String, +t: SType, s: Scope()) -> Scope():
  svar{x, t} <> s

# The names a pattern binds, with their types, before those of s: its nodes,
# relationships and paths.

def bind_maybe(m: Maybe<&2, String>, +t: SType, s: Scope()) -> Scope():
  match m:
    case None{}:
      s
    case Some{x}:
      svar{x, t} <> s

# a relationship, or the list of them where the pattern has a length
def rel_type(range: A.CypherRange) -> SType:
  match range:
    case A.range_none{}:
      st_rel{}
    case _:
      st_list{st_rel{}}

def bind_node(chi: A.CypherNodePattern, s: Scope()) -> Scope():
  match chi:
    case A.cypher_node_pattern{x, _, _, _}:
      bind_maybe(x, st_node{}, s)

def bind_segments(segments: List<&2, A.CypherRelationshipSegment>, s: Scope()) -> Scope():
  match segments:
    case Nil{}:
      s
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, x, _, range, _, _}, chi} <> rest:
      bind_maybe(x, rel_type(range), bind_node(chi, bind_segments(rest, s)))

def bind_chain(chain: A.CypherPatternChain, s: Scope()) -> Scope():
  match chain:
    case A.cypher_pattern_chain{chi, segments}:
      bind_node(chi, bind_segments(segments, s))

def bind_parts(parts: List<&2, A.CypherPatternPart>, s: Scope()) -> Scope():
  match parts:
    case Nil{}:
      s
    case A.pattern_part_anonymous{chain} <> rest:
      bind_chain(chain, bind_parts(rest, s))
    case A.pattern_part_named{x, chain} <> rest:
      bind(x, st_path{}, bind_chain(chain, bind_parts(rest, s)))
    case A.pattern_part_shortest{x, _, chain} <> rest:
      bind_maybe(x, st_path{}, bind_chain(chain, bind_parts(rest, s)))

def bind_pattern(pattern: A.CypherPattern, s: Scope()) -> Scope():
  match pattern:
    case A.cypher_pattern{parts}:
      bind_parts(parts, s)

# every name of names is one of s: a tested pattern introduces none
def bound_in(names: Scope(), +s: Scope()) -> Bool:
  match names:
    case Nil{}:
      True{}
    case svar{x, _} <> rest:
      Bool.and(Maybe.is_some(&2, SType, scope_get(x, s)), bound_in(rest, s))

# the aggregation flag where a name is local (a comprehension, a quantifier,
# reduce): its values are not rows, so nothing there can be aggregated over
# them (List12 [7])
def local(a: SAgg) -> SAgg:
  match a:
    case sagg_inside{}:
      sagg_inside{}
    case _:
      sagg_forbidden{}

# --- Types of collections ---------------------------------------------------------

def join_known(+a: SType, +b: SType) -> SType:
  Bool.pick(SType, U32.is_eq(st_tag(a), st_tag(b)), a, st_any{})

def join_with(+b: SType, +a: SType) -> SType:
  match b:
    case st_null{}:
      a
    case st_any{}:
      st_any{}
    case st_list{+y}:
      match a:
        case st_null{}:
          st_list{y}
        case st_list{x}:
          st_list{join_with(y, x)}
        case _:
          st_any{}
    case _:
      match a:
        case st_null{}:
          b
        case st_any{}:
          st_any{}
        case _:
          join_known(a, b)

# The type of a value that has one type or the other: theirs if they agree
# (lists of what their elements agree on), null being of every type.
def st_join(a: SType, b: SType) -> SType:
  join_with(b, a)

# the type of the elements of a list; of anything else nothing is known
def st_elem(+t: SType) -> SType:
  match t:
    case st_list{elem}:
      elem
    case _:
      st_any{}

# --- Values ------------------------------------------------------------------------

# the type of a value; a list's elements have one type if they agree
def type_of(+value: A.CypherValue) -> SType:
  match value:
    case A.cypher_null{}: st_null{}
    case A.cypher_bool{_}: st_bool{}
    case A.cypher_integer{_}: st_int{}
    case A.cypher_float{_}: st_float{}
    case A.cypher_string{_}: st_string{}
    case A.cypher_list{Nil{}}: st_list{st_null{}}
    case A.cypher_list{head <> rest}: st_list{st_join(type_of(head), st_elem(type_of(A.cypher_list{rest})))}
    case A.cypher_map{_}: st_map{}
    case A.cypher_node{_}: st_node{}
    case A.cypher_relationship{_}: st_rel{}
    case A.cypher_path{_}: st_path{}
    case _: st_any{}

# --- Operators ---------------------------------------------------------------------

def tag_in(+t: SType, +tags: List<&2, U32>) -> Bool:
  List.contains(~U32, ~U32.is_eq, tags, st_tag(t))

# t, unless the operand is one of a wrong type
def unless(bad: Bool, t: SType) -> Maybe<&2, SType>:
  match bad:
    case True{}: None{}
    case False{}: Some{t}

# --- What a name bound before may be matched as -------------------------------------

# A name of type t may stand for a node in a pattern only if t may be a node:
# not a value (Match1 [11]: true, 123, 'foo', [], {x: 1}; a property's value
# is none either), a list (Match3 [30]), a relationship (Match2 [9]) or a
# path (Match1 [8]).
def holds_node(t: SType) -> Bool:
  match t:
    case st_any{}: True{}
    case st_null{}: True{}
    case st_node{}: True{}
    case _: False{}

# ... for a relationship (Match2 [13], Match1 [7], Match1 [10])
def holds_rel(t: SType) -> Bool:
  match t:
    case st_any{}: True{}
    case st_null{}: True{}
    case st_rel{}: True{}
    case _: False{}

# ... for a variable-length relationship, a list of relationships: a list
# whose elements may be relationships (Match1 [9]: a node cannot; nor, as
# Match2 [13] says of a relationship, a value)
def holds_rels(t: SType) -> Bool:
  match t:
    case st_any{}: True{}
    case st_null{}: True{}
    case st_list{e}: holds_rel(e)
    case _: False{}

# DELETE takes nodes, relationships, paths (and lists of them, or null): a
# Boolean, number, string or map is refused (Delete5 [9])
def deletable(t: SType) -> Bool:
  match t:
    case st_bool{}: False{}
    case st_int{}: False{}
    case st_float{}: False{}
    case st_string{}: False{}
    case st_map{}: False{}
    case _: True{}

# t may be a truth value: Boolean1-4 refuse numbers, strings, lists and maps
# in AND, OR, XOR and NOT, Pattern1 [11] a node in WHERE
def may_be_bool(+t: SType) -> Bool:
  tag_in(t, [0, 1, 2])

# e.k: of a map, a node, a relationship or null (Map1 [6], Graph6 [9] refuse
# the rest with a TypeError, MatchWhere1 [14] a path). A map's entry can be a
# node, a stored property cannot.
def property_type(+t: SType) -> Maybe<&2, SType>:
  match t:
    case st_node{}: Some{st_value{}}
    case st_rel{}: Some{st_value{}}
    case st_value{}: Some{st_value{}}
    case _: unless(Bool.not(tag_in(t, [0, 1, 7])), st_any{})

# e[i] (List1 [6] refuses Booleans, numbers and strings)
def index_type(+t: SType) -> Maybe<&2, SType>:
  unless(tag_in(t, [2, 3, 4, 5]), st_elem(t))

# e[i..j]
def slice_type(+t: SType) -> SType:
  match t:
    case st_list{elem}: st_list{elem}
    case st_string{}: st_string{}
    case _: st_any{}

def numeric_type(+left: SType, +right: SType) -> SType:
  match left right:
    case st_int{} st_int{}: st_int{}
    case st_int{} st_float{}: st_float{}
    case st_float{} st_int{}: st_float{}
    case st_float{} st_float{}: st_float{}
    case _ _: st_any{}

# + adds numbers and durations, joins strings, and adds to a list
def add_type(+left: SType, +right: SType) -> SType:
  match left right:
    case st_string{} st_string{}: st_string{}
    case st_list{elem} _: st_list{st_any{}}
    case _ st_list{elem}: st_list{st_any{}}
    case _ _: numeric_type(left, right)

# -, *, /, %, ^ have no Boolean or string operand (Quantifier1-4 [15, 16]);
# ^ always gives a float
def arithmetic_type(+left: SType, +right: SType, +t: SType) -> Maybe<&2, SType>:
  unless(Bool.or(tag_in(left, [2, 5]), tag_in(right, [2, 5])), t)

# the type of l op r for the operators that read two values (AND, OR and XOR
# read two truths: they are not in this table). List5 [42]: what follows IN is
# a list. A comparison takes any two values (null where they do not compare).
def operator_type(+op: A.CypherBinaryOp, +left: SType, +right: SType) -> Maybe<&2, SType>:
  match op:
    case A.binary_or{}: None{}
    case A.binary_xor{}: None{}
    case A.binary_and{}: None{}
    case A.binary_in{}: unless(Bool.not(tag_in(right, [0, 1, 6])), st_bool{})
    case A.binary_add{}: Some{add_type(left, right)}
    case A.binary_sub{}: arithmetic_type(left, right, numeric_type(left, right))
    case A.binary_mul{}: arithmetic_type(left, right, numeric_type(left, right))
    case A.binary_div{}: arithmetic_type(left, right, numeric_type(left, right))
    case A.binary_mod{}: arithmetic_type(left, right, numeric_type(left, right))
    case A.binary_pow{}: arithmetic_type(left, right, st_float{})
    case _: Some{st_bool{}}

def is_logic(+op: A.CypherBinaryOp) -> Bool:
  match op:
    case A.binary_or{}: True{}
    case A.binary_xor{}: True{}
    case A.binary_and{}: True{}
    case _: False{}

# --- Functions ---------------------------------------------------------------------
# Names are in lower case: function names are case-insensitive.

def is_aggregate(+name: String) -> Bool:
  match name:
    case "count": True{}
    case "sum": True{}
    case "avg": True{}
    case "min": True{}
    case "max": True{}
    case "collect": True{}
    case "percentilecont": True{}
    case "percentiledisc": True{}
    case "stdev": True{}
    case "stdevp": True{}
    case _: False{}

# the functions there are (ExprEval.apply_function evaluates each)
def function_names() -> List<&2, String>:
  [
    "abs",
    "acos",
    "all",
    "any",
    "asin",
    "atan",
    "atan2",
    "avg",
    "ceil",
    "coalesce",
    "collect",
    "cos",
    "cot",
    "count",
    "date",
    "datetime",
    "degrees",
    "duration",
    "e",
    "endnode",
    "exp",
    "floor",
    "haversin",
    "head",
    "id",
    "isempty",
    "keys",
    "labels",
    "last",
    "left",
    "length",
    "localdatetime",
    "localtime",
    "log",
    "log10",
    "ltrim",
    "max",
    "min",
    "nodes",
    "none",
    "percentilecont",
    "percentiledisc",
    "pi",
    "properties",
    "radians",
    "rand",
    "range",
    "relationships",
    "replace",
    "reverse",
    "right",
    "round",
    "rtrim",
    "sign",
    "sin",
    "single",
    "size",
    "split",
    "sqrt",
    "startnode",
    "stdev",
    "stdevp",
    "substring",
    "sum",
    "tail",
    "tan",
    "time",
    "timestamp",
    "toboolean",
    "tofloat",
    "tointeger",
    "tolower",
    "tostring",
    "toupper",
    "trim",
    "type",
    "$mapprojection",
  ]

# shortestPath(pattern), allShortestPaths(pattern): their argument is a
# pattern by their own syntax (openCypher 9, "Shortest path")
def is_shortest(+name: String) -> Bool:
  Bool.or(String.eq(name, "shortestpath"), String.eq(name, "allshortestpaths"))

# a name with a dot is in a namespace (date.truncate, or a user's), which is
# looked up at run time; any other must be a function of the language
# (Return2 [18])
def is_function(+name: String) -> Bool:
  Bool.or(List.contains(~String, ~String.eq, function_names(), name), Bool.or(E.is_temporal_namespace(name), String.contains(name, ".")))

# what a call of a name is
type SFunction is Data:
  function_aggregate{}
  function_shortest{}
  # takes values and gives one
  function_plain{}
  function_unknown{}

def function_kind(+name: String) -> SFunction:
  Bool.pick(
    SFunction,
    is_aggregate(name),
    function_aggregate{},
    Bool.pick(SFunction, is_shortest(name), function_shortest{}, Bool.pick(SFunction, is_function(name), function_plain{}, function_unknown{}))
  )

# rand() gives each row another value, so an aggregation cannot hold one
# (Return6 [15])
def is_free_rand(+f: String, a: SAgg) -> Bool:
  match a:
    case sagg_inside{}:
      String.eq(f, "rand")
    case _:
      False{}

# t, if the argument may be of one of the given kinds (tags; 0 and 1, unknown
# and null, are fine everywhere)
def takes(+arg: SType, +tags: List<&2, U32>, t: SType) -> Maybe<&2, SType>:
  unless(Bool.not(tag_in(arg, 0 <> 1 <> tags)), t)

# The type of a call, from its first argument's type (null if it has none).
# A function that is not here takes and gives any value as far as this goes.
def call_type(+name: String, +arg: SType) -> Maybe<&2, SType>:
  match name:
    # of a node (Graph3 [8]), a relationship (Graph4 [7]), a path, string or
    # list (Path3 [2, 3]), a map, node or relationship (Graph9 [5-7]), a string
    # or list (List6 [5]), a string, list or map
    case "labels": takes(arg, [8], st_list{st_string{}})
    case "type": takes(arg, [9], st_string{})
    case "length": takes(arg, [5, 6, 10], st_int{})
    case "properties": takes(arg, [7, 8, 9], st_map{})
    case "size": takes(arg, [5, 6], st_int{})
    case "isempty": takes(arg, [5, 6, 7], st_bool{})
    case "nodes": Some{st_list{st_node{}}}
    case "relationships": Some{st_list{st_rel{}}}
    case "collect": Some{st_list{arg}}
    case "head": Some{st_elem(arg)}
    case "last": Some{st_elem(arg)}
    case "count": Some{st_int{}}
    # (openCypher 9 does not say what an id is; here it is a string)
    case "id": Some{st_any{}}
    case "tostring": Some{st_string{}}
    case "tointeger": Some{st_int{}}
    case "tofloat": Some{st_float{}}
    case "toboolean": Some{st_bool{}}
    case "startnode": Some{st_node{}}
    case "endnode": Some{st_node{}}
    case "keys": Some{st_list{st_string{}}}
    case "range": Some{st_list{st_int{}}}
    case "split": Some{st_list{st_string{}}}
    case "tolower": Some{st_string{}}
    case "toupper": Some{st_string{}}
    case _: Some{st_any{}}
