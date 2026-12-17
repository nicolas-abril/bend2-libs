# The semantics of =, <> and IN, written from the definition and not from the
# evaluator: "Formal Semantics of the Language Cypher" (Francis et al.,
# arXiv:1802.09984v2), section 6.1, "Value Comparisons" and the IN rules of
# "Operations on (non-)empty lists". As in Formal.bend, None{} is "the paper
# defines no value here", never an error.
#
# What the paper leaves undefined, and so is None here:
# - = between two non-composite values of different kinds (1 = 'a', a node
#   and a relationship, true = 1): the rules "Base Types" and "Identifiers"
#   ask for the same base type, or two identifiers of the same sort.
# - = where a value is not a value of the paper and no rule speaks of it:
#   floats, byte strings, temporal values and points among themselves (the
#   paper's base types are the integers and the strings; a float's equality
#   is not identity, NaN = NaN is false, so the "Base Types" rule cannot
#   honestly cover it).
# - a map whose list of pairs repeats a key (the paper's maps have distinct
#   keys), and a path with an element that is not an identifier.
# - a comparison one of whose parts is undefined ([1] = ['a']): the rules for
#   lists and maps and IN speak of the values of the parts' comparisons.
# - IN where the right side is not a list (the null rule covers the six
#   comparison operators only).
#
# One reading goes beyond the letter: true = false. The paper lists true and
# false as values but not as a base type; its last rule calls every
# non-composite value's type a base type, and that is the reading taken, so
# two booleans compare by identity (b_bool below is the only place).
import Base
import ./Word64.bend as W
import ./Ast.bend as A
import ./Runtime.bend as R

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

def answer(m: Maybe<&2, Truth>) -> Maybe<&2, A.CypherValue>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      Some{truth_value(t)}

# "true if all are true; null if none is false and some is null; false
# otherwise" (the lists' and the maps' rule), for two
def both3(x: Truth, y: Truth) -> Truth:
  match x:
    case yes{}:
      y
    case no{}:
      no{}
    case unknown{}:
      match y:
        case yes{}:
          unknown{}
        case no{}:
          no{}
        case unknown{}:
          unknown{}

# "true if one is true; null if none is true and some is null; false
# otherwise" (IN's rule), for two
def either3(x: Truth, y: Truth) -> Truth:
  match x:
    case yes{}:
      yes{}
    case no{}:
      y
    case unknown{}:
      match y:
        case yes{}:
          yes{}
        case no{}:
          unknown{}
        case unknown{}:
          unknown{}

# the rules speak of the values of the parts' comparisons: where one has no
# value, neither has the whole
def both(a: Maybe<&2, Truth>, b: Maybe<&2, Truth>) -> Maybe<&2, Truth>:
  match a:
    case None{}:
      None{}
    case Some{x}:
      match b:
        case None{}:
          None{}
        case Some{y}:
          Some{both3(x, y)}

def either(a: Maybe<&2, Truth>, b: Maybe<&2, Truth>) -> Maybe<&2, Truth>:
  match a:
    case None{}:
      None{}
    case Some{x}:
      match b:
        case None{}:
          None{}
        case Some{y}:
          Some{either3(x, y)}

# --- Base types and identifiers --------------------------------------------------

def b_bool(x: Bool, y: Bool) -> Bool:
  match x:
    case True{}:
      y
    case False{}:
      Bool.not(y)

# --- Paths -----------------------------------------------------------------------
# path(n1, r1, n2, ...) is a sequence of identifiers, and two paths are equal
# when they are the same sequence. An identifier is the id of a node or a
# relationship value; a node's id is never a relationship's (N and R are
# disjoint).

def same_identifier(x: A.CypherValue, y: A.CypherValue) -> Maybe<&2, Bool>:
  match x:
    case A.cypher_node{A.cypher_node_value{i, _, _}}:
      match y:
        case A.cypher_node{A.cypher_node_value{j, _, _}}:
          Some{String.eq(i, j)}
        case A.cypher_relationship{_}:
          Some{False{}}
        case _:
          None{}
    case A.cypher_relationship{A.cypher_relationship_value{i, _, _, _, _}}:
      match y:
        case A.cypher_relationship{A.cypher_relationship_value{j, _, _, _, _}}:
          Some{String.eq(i, j)}
        case A.cypher_node{_}:
          Some{False{}}
        case _:
          None{}
    case _:
      None{}

def same_and(a: Maybe<&2, Bool>, b: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match a:
    case None{}:
      None{}
    case Some{x}:
      match b:
        case None{}:
          None{}
        case Some{y}:
          Some{Bool.and(x, y)}

def same_path(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> Maybe<&2, Bool>:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          Some{True{}}
        case y <> yr:
          Some{False{}}
    case x <> xr:
      match ys:
        case Nil{}:
          Some{False{}}
        case y <> yr:
          same_and(same_identifier(x, y), same_path(xr, yr))

def same_truth(m: Maybe<&2, Bool>) -> Maybe<&2, Truth>:
  match m:
    case None{}:
      None{}
    case Some{c}:
      Some{truth(c)}

# --- Lists and maps: their sizes and keys ---------------------------------------

# n = m, for list(w1..wn) and list(w'1..w'm)
def same_length(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> Bool:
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
          same_length(xr, yr)

# the same number of keys
def same_count(xs: List<&2, A.CypherMapEntry>, ys: List<&2, A.CypherMapEntry>) -> Bool:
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
          same_count(xr, yr)

# k is one of the map's keys
def has_key(+k: String, pairs: List<&2, A.CypherMapEntry>) -> Bool:
  match pairs:
    case Nil{}:
      False{}
    case A.cypher_map_entry{key, value} <> rest:
      Bool.pick(Bool, String.eq(k, key), True{}, has_key(k, rest))

# e.k for a map: w_i where k = k_i, null where no pair has the key
def pairs_get(+k: String, pairs: List<&2, A.CypherMapEntry>) -> A.CypherValue:
  match pairs:
    case Nil{}:
      A.cypher_null{}
    case A.cypher_map_entry{key, value} <> rest:
      Bool.pick(A.CypherValue, String.eq(k, key), value, pairs_get(k, rest))

# {k1..km} is a subset of {k'1..k'l}
def keys_in(xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case A.cypher_map_entry{key, value} <> rest:
      Bool.and(has_key(key, ys), keys_in(rest, ys))

# m = l and {k1..km} = {k'1..k'm}: each set is a subset of the other
def same_keys(+xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> Bool:
  Bool.and(same_count(xs, ys), Bool.and(keys_in(xs, ys), keys_in(ys, xs)))

# the pairs are a map of the paper: no key twice
def distinct_keys(pairs: List<&2, A.CypherMapEntry>) -> Bool:
  match pairs:
    case Nil{}:
      True{}
    case A.cypher_map_entry{key, value} <> +rest:
      Bool.and(Bool.not(has_key(key, rest)), distinct_keys(rest))

# --- [[e = e']] ------------------------------------------------------------------
#
# eq3(a, b, False{}) is the value of a = b. The rules for lists and maps are
# in two steps, and `inside` says the first is done: with inside, two lists
# are compared position by position (their lengths were found equal), and a
# map's pairs are each compared with the other map's value of the key (the
# key sets were found equal). The parts themselves compare from the start
# (inside False{}).
#
# The rules, in the paper's order:
# - Nulls: null if either is null.
# - Base Types: two integers, two strings (and two booleans, see the top):
#   true if they are the same, false otherwise.
# - Identifiers: two nodes or two relationships: true if the ids are the same.
# - Empty maps: if one is map(), true if both are, false otherwise.
# - Non-empty maps, same number of keys: if the key sets are equal, true if
#   a.k = b.k is true for every key, null if none is false and one is null,
#   false otherwise; false if the key sets differ.
# - Non-empty maps, different number of keys: false.
# - Lists: list() = list() is true; different lengths, false; else true if
#   every w_i = w'_i is true, null if none is false and one is null, false
#   otherwise.
# - Paths: true if they are the same path, false otherwise.
# - Mismatched composite types: a map, list or path and a non-null value of
#   another type: false.
def eq3(a: A.CypherValue, b: A.CypherValue, inside: Bool) -> Maybe<&2, Truth>:
  match a b:
    case A.cypher_null{} _:
      Some{unknown{}}
    case _ A.cypher_null{}:
      Some{unknown{}}
    case A.cypher_bool{x} A.cypher_bool{y}:
      Some{truth(b_bool(x, y))}
    case A.cypher_integer{x} A.cypher_integer{y}:
      Some{truth(W.w_eq(x, y))}
    case A.cypher_string{x} A.cypher_string{y}:
      Some{truth(String.eq(x, y))}
    case A.cypher_node{A.cypher_node_value{x, _, _}} A.cypher_node{A.cypher_node_value{y, _, _}}:
      Some{truth(String.eq(x, y))}
    case A.cypher_relationship{A.cypher_relationship_value{x, _, _, _, _}} A.cypher_relationship{A.cypher_relationship_value{y, _, _, _, _}}:
      Some{truth(String.eq(x, y))}
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      Some{yes{}}
    case A.cypher_list{+x <> +xs} A.cypher_list{+y <> +ys}:
      match inside:
        case True{}:
          both(eq3(x, y, False{}), eq3(A.cypher_list{xs}, A.cypher_list{ys}, True{}))
        case False{}:
          Bool.pick(
            Maybe<&2, Truth>,
            same_length(xs, ys),
            both(eq3(x, y, False{}), eq3(A.cypher_list{xs}, A.cypher_list{ys}, True{})),
            Some{no{}}
          )
    case A.cypher_list{_} A.cypher_list{_}:
      Some{no{}}
    case A.cypher_map{Nil{}} A.cypher_map{Nil{}}:
      Some{yes{}}
    case A.cypher_map{Nil{}} A.cypher_map{y <> ys}:
      match inside:
        case True{}:
          Some{yes{}}
        case False{}:
          Bool.pick(Maybe<&2, Truth>, distinct_keys(y <> ys), Some{no{}}, None{})
    case A.cypher_map{A.cypher_map_entry{+k, +w} <> +rest} A.cypher_map{+ys}:
      match inside:
        case True{}:
          both(eq3(w, pairs_get(k, ys), False{}), eq3(A.cypher_map{rest}, A.cypher_map{ys}, True{}))
        case False{}:
          Bool.pick(
            Maybe<&2, Truth>,
            Bool.and(distinct_keys(A.cypher_map_entry{k, w} <> rest), distinct_keys(ys)),
            Bool.pick(
              Maybe<&2, Truth>,
              same_keys(A.cypher_map_entry{k, w} <> rest, ys),
              both(eq3(w, pairs_get(k, ys), False{}), eq3(A.cypher_map{rest}, A.cypher_map{ys}, True{})),
              Some{no{}}
            ),
            None{}
          )
    case A.cypher_path{xs} A.cypher_path{ys}:
      same_truth(same_path(xs, ys))
    case A.cypher_list{_} _:
      Some{no{}}
    case _ A.cypher_list{_}:
      Some{no{}}
    case A.cypher_map{_} _:
      Some{no{}}
    case _ A.cypher_map{_}:
      Some{no{}}
    case A.cypher_path{_} _:
      Some{no{}}
    case _ A.cypher_path{_}:
      Some{no{}}
    case _ _:
      None{}

# [[a = b]]
def v_eq(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  answer(eq3(a, b, False{}))

# --- [[e <> e']] -----------------------------------------------------------------
# The paper spells out only the null rule for <> (null if either is null). It
# is defined here as the three-valued negation of =: true where = is false,
# false where it is true, null where it is null, and undefined where = is.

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

# [[a <> b]]
def v_neq(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  answer(negated(eq3(a, b, False{})))

# --- [[e' IN e]] -----------------------------------------------------------------
# On list(w1..wn): true if e' = w_i is true for some i; null if for none, and
# e' = w_i is null for some i; false otherwise. On list(): false.

def in3(+needle: A.CypherValue, ws: List<&2, A.CypherValue>) -> Maybe<&2, Truth>:
  match ws:
    case Nil{}:
      Some{no{}}
    case w <> rest:
      either(eq3(needle, w, False{}), in3(needle, rest))

# [[a IN b]]: a is e', b the list
def v_in(+a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match b:
    case A.cypher_list{ws}:
      answer(in3(a, ws))
    case _:
      None{}
