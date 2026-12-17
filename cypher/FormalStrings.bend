# The semantics of Cypher's string predicates, written from the definition
# and not from the evaluator: "Formal Semantics of the Language Cypher"
# (Francis et al., arXiv:1802.09984v2), section 6.1, "Strings" (page 16).
#
# For e and e' whose values are strings or null:
#   e STARTS WITH e' = true  if there is s with [[e]] = [[e']] . s
#   e ENDS WITH e'   = true  if there is s with [[e]] = s . [[e']]
#   e CONTAINS e'    = true  if there are s1, s2 with [[e]] = s1 . [[e']] . s2
#   each             = null  if [[e]] or [[e']] is null
#                    = false otherwise
# and the paper defines nothing for a value of another type: None{}.
#
# The "there is s" of each rule is one of the three relations below, each
# defined by recursion on the strings alone. FormalStringsProof.bend proves
# that each relation holds exactly when the rule's strings exist, and that
# the evaluator answers what this file defines.
#
# Two characters are the same when Base's Char.is_eq says so (String.eq is
# that test on every character).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R

# p . s = t for some s: p is empty, or p and t start with the same character
# and the rest of p is a prefix of the rest of t
def is_prefix(p: String, t: String) -> Bool:
  match p t:
    case SNil{} _:
      True{}
    case SCon{y, yt} SNil{}:
      False{}
    case SCon{y, yt} SCon{x, xt}:
      Bool.and(Char.is_eq(x, y), is_prefix(yt, xt))

# s . p = t for some s: p is t (s empty), or p is a suffix of t without its
# first character (s starts with that character)
def is_suffix(+p: String, t: String) -> Bool:
  match t:
    case SNil{}:
      String.eq(SNil{}, p)
    case SCon{h, +tt}:
      Bool.or(String.eq(SCon{h, tt}, p), is_suffix(p, tt))

# s1 . p . s2 = t for some s1, s2: p is a prefix of t (s1 empty), or p is
# inside t without its first character (s1 starts with that character)
def is_infix(+p: String, t: String) -> Bool:
  match t:
    case SNil{}:
      is_prefix(p, SNil{})
    case SCon{h, +tt}:
      Bool.or(is_prefix(p, SCon{h, tt}), is_infix(p, tt))

# [[e STARTS WITH e']]: a is [[e]], b is [[e']]
def v_starts_with(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_string{t} A.cypher_string{p}:
      Some{A.cypher_bool{is_prefix(p, t)}}
    case A.cypher_string{t} A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_string{p}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_null{}:
      Some{A.cypher_null{}}
    case _ _:
      None{}

# [[e ENDS WITH e']]
def v_ends_with(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_string{t} A.cypher_string{p}:
      Some{A.cypher_bool{is_suffix(p, t)}}
    case A.cypher_string{t} A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_string{p}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_null{}:
      Some{A.cypher_null{}}
    case _ _:
      None{}

# [[e CONTAINS e']]
def v_contains(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_string{t} A.cypher_string{p}:
      Some{A.cypher_bool{is_infix(p, t)}}
    case A.cypher_string{t} A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_string{p}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_null{}:
      Some{A.cypher_null{}}
    case _ _:
      None{}
