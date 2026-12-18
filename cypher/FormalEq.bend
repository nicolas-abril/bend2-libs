# The meaning of =, <> and IN on values. Sources: the TCK (Comparison1,
# List3, List5, Null3, Temporal7), CIP2016-06-14 ("Comparability and
# equality"; below, the CIP), and the paper "Formal Semantics of the Language
# Cypher" (Francis et al., arXiv:1802.09984v2), section 6.1, whose rules for
# nulls, base types, identifiers, lists, maps and paths are these.
#
# Undefined (None{}), because the CIP leaves values of "additional,
# non-canonical types" to implementations: = between two byte strings and
# between two points, and any comparison that needs one of these.
import Base
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Temporal.bend as T
import ./Ast.bend as A
import ./Outcome.bend as O

# the value of a comparison: true, false or null
type Truth is Data:
  yes{}
  no{}
  unknown{}

def truth(c: Bool) -> Truth:
  match c:
    case True{}:
      yes{}
    case False{}:
      no{}

def truth_value(t: Truth) -> A.CypherValue:
  match t:
    case yes{}:
      A.cypher_bool{True{}}
    case no{}:
      A.cypher_bool{False{}}
    case unknown{}:
      A.cypher_null{}

def answer(m: Maybe<&2, Truth>) -> O.Outcome:
  match m:
    case None{}:
      O.undefined{}
    case Some{t}:
      O.gives{truth_value(t)}

# conjunction (the CIP's table): false if one is false, else null if one is
# null, else true
def both3(x: Truth, y: Truth) -> Truth:
  match x y:
    case no{} _:
      no{}
    case yes{} _:
      y
    case unknown{} no{}:
      no{}
    case unknown{} _:
      unknown{}

# disjunction: true if one is true, else null if one is null, else false
def either3(x: Truth, y: Truth) -> Truth:
  match x y:
    case yes{} _:
      yes{}
    case no{} _:
      y
    case unknown{} yes{}:
      yes{}
    case unknown{} _:
      unknown{}

def both(a: Maybe<&2, Truth>, b: Maybe<&2, Truth>) -> Maybe<&2, Truth>:
  match a b:
    case Some{x} Some{y}:
      Some{both3(x, y)}
    case _ _:
      None{}

def either(a: Maybe<&2, Truth>, b: Maybe<&2, Truth>) -> Maybe<&2, Truth>:
  match a b:
    case Some{x} Some{y}:
      Some{either3(x, y)}
    case _ _:
      None{}

# --- Paths -----------------------------------------------------------------------
# CIP: "as if they were a list of alternating nodes and relationships"; the
# paper: they are the same path. A node and a relationship are their ids.

def same_step(x: A.CypherValue, y: A.CypherValue) -> Bool:
  match x y:
    case A.cypher_node{A.cypher_node_value{i, _, _}} A.cypher_node{A.cypher_node_value{j, _, _}}:
      String.eq(i, j)
    case A.cypher_relationship{A.cypher_relationship_value{i, _, _, _, _}} A.cypher_relationship{A.cypher_relationship_value{j, _, _, _, _}}:
      String.eq(i, j)
    case _ _:
      False{}

def is_step(x: A.CypherValue) -> Bool:
  match x:
    case A.cypher_node{_}:
      True{}
    case A.cypher_relationship{_}:
      True{}
    case _:
      False{}

# (None: one of them holds something that is neither, so it is no path)
def same_path(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> Maybe<&2, Truth>:
  match xs ys:
    case Nil{} Nil{}:
      Some{yes{}}
    case +x <> xr +y <> yr:
      Bool.pick(Maybe<&2, Truth>, Bool.and(is_step(x), is_step(y)), both(Some{truth(same_step(x, y))}, same_path(xr, yr)), None{})
    case _ _:
      Some{no{}}

# --- Maps ------------------------------------------------------------------------

# a map without its entry k: the value of k, and the other entries
type Taken is Data:
  taken{value: A.CypherValue, others: List<&2, A.CypherMapEntry>}

def keeping(entry: A.CypherMapEntry, t: Maybe<&2, Taken>) -> Maybe<&2, Taken>:
  match t:
    case None{}:
      None{}
    case Some{taken{value, others}}:
      Some{taken{value, entry <> others}}

# None when k is not one of its keys
def take(entries: List<&2, A.CypherMapEntry>, +k: String) -> Maybe<&2, Taken>:
  match entries:
    case Nil{}:
      None{}
    case A.cypher_map_entry{+key, +value} <> +rest:
      Bool.pick(Maybe<&2, Taken>, String.eq(k, key), Some{taken{value, rest}}, keeping(A.cypher_map_entry{key, value}, take(rest, k)))

# the rule of an entry: its key is one of the other map's, the two values are
# equal, and so are the maps without the key
def entry_eq(t: Maybe<&2, Taken>, eq: A.CypherValue -> Maybe<&2, Truth>, rest: List<&2, A.CypherMapEntry> -> Maybe<&2, Truth>) -> Maybe<&2, Truth>:
  match t:
    case None{}:
      Some{no{}}
    case Some{taken{value, others}}:
      both(eq(value), rest(others))

# --- [[a = b]] --------------------------------------------------------------------
def eq3(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, Truth>:
  match a b:
    # null = anything is null (Null3 [2], Comparison1 [15])
    case A.cypher_null{} _:
      Some{unknown{}}
    case _ A.cypher_null{}:
      Some{unknown{}}
    # numbers: by value, across the two types, an integer not rounded to a float
    # (CIP: "as if coerced to unlimited precision big decimals"). NaN equals
    # nothing (Comparison1 [8])
    case A.cypher_integer{x} A.cypher_integer{y}:
      Some{truth(W.w_eq(x, y))}
    case A.cypher_float{x} A.cypher_float{y}:
      Some{truth(FL.eq(x, y))}
    case A.cypher_integer{x} A.cypher_float{y}:
      Some{truth(Cmp.is_eq(FL.i64_cmp_f64(x, y)))}
    case A.cypher_float{x} A.cypher_integer{y}:
      Some{truth(Cmp.is_eq(FL.i64_cmp_f64(y, x)))}
    case A.cypher_bool{True{}} A.cypher_bool{y}:
      Some{truth(y)}
    case A.cypher_bool{False{}} A.cypher_bool{y}:
      Some{truth(Bool.not(y))}
    case A.cypher_string{x} A.cypher_string{y}:
      Some{truth(String.eq(x, y))}
    # two temporal values of one type: neither is before the other; two
    # durations: the same components (CIP; Temporal7)
    case A.cypher_date{_} A.cypher_date{_}:
      Some{truth(T.temporal_eq(a, b))}
    case A.cypher_time{_, _} A.cypher_time{_, _}:
      Some{truth(T.temporal_eq(a, b))}
    case A.cypher_local_time{_} A.cypher_local_time{_}:
      Some{truth(T.temporal_eq(a, b))}
    case A.cypher_local_datetime{_, _} A.cypher_local_datetime{_, _}:
      Some{truth(T.temporal_eq(a, b))}
    case A.cypher_datetime{_, _, _, _} A.cypher_datetime{_, _, _, _}:
      Some{truth(T.temporal_eq(a, b))}
    case A.cypher_duration{_} A.cypher_duration{_}:
      Some{truth(T.temporal_eq(a, b))}
    case A.cypher_bytes{_} A.cypher_bytes{_}:
      None{}
    case A.cypher_point{_} A.cypher_point{_}:
      None{}
    # nodes, relationships and paths: the same one (Comparison1 [4], [5], [14])
    case A.cypher_node{A.cypher_node_value{x, _, _}} A.cypher_node{A.cypher_node_value{y, _, _}}:
      Some{truth(String.eq(x, y))}
    case A.cypher_relationship{A.cypher_relationship_value{x, _, _, _, _}} A.cypher_relationship{A.cypher_relationship_value{y, _, _, _, _}}:
      Some{truth(String.eq(x, y))}
    case A.cypher_path{xs} A.cypher_path{ys}:
      same_path(xs, ys)
    # lists: the conjunction of their elements' equalities and of their lengths'
    # (CIP; Comparison1 [6], List3): they end together
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      Some{yes{}}
    case A.cypher_list{x <> xs} A.cypher_list{y <> ys}:
      both(eq3(x, y), eq3(A.cypher_list{xs}, A.cypher_list{ys}))
    case A.cypher_list{_} A.cypher_list{_}:
      Some{no{}}
    # maps: the same keys, and the conjunction of their values' equalities (CIP
    # "New map equality"; Comparison1 [7])
    case A.cypher_map{Nil{}} A.cypher_map{Nil{}}:
      Some{yes{}}
    case A.cypher_map{A.cypher_map_entry{key, value} <> rest} A.cypher_map{ys}:
      entry_eq(take(ys, key), other => eq3(value, other), others => eq3(A.cypher_map{rest}, A.cypher_map{others}))
    case A.cypher_map{_} A.cypher_map{_}:
      Some{no{}}
    # values of different types are not equal (CIP; Comparison1 [9], List3 [1])
    case _ _:
      Some{no{}}

def v_eq(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  answer(eq3(a, b))

# a <> b is NOT (a = b) (CIP "Operators")
def not3(t: Truth) -> Truth:
  match t:
    case yes{}:
      no{}
    case no{}:
      yes{}
    case unknown{}:
      unknown{}

def negated(m: Maybe<&2, Truth>) -> Maybe<&2, Truth>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      Some{not3(t)}

def v_neq(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  answer(negated(eq3(a, b)))

# --- [[a IN b]] -------------------------------------------------------------------
# true if a equals one of the list's elements; else null if one of these
# comparisons is null; else false, as on the empty list (List5; the paper). Null
# in a null list; another value is no list (List5 [42])

def in3(+needle: A.CypherValue, ws: List<&2, A.CypherValue>) -> Maybe<&2, Truth>:
  match ws:
    case Nil{}:
      Some{no{}}
    case w <> rest:
      either(eq3(needle, w), in3(needle, rest))

def v_in(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  match b:
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_list{ws}:
      answer(in3(a, ws))
    case _:
      O.type_error()
