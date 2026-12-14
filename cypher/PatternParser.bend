import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Parser.bend as P

# The graph-pattern grammar, for clauses (MATCH, CREATE, MERGE) and expressions
# (pattern expressions, pattern comprehensions, EXISTS (...)).
#
# A node's or relationship's properties and WHERE predicate are expressions, and
# expressions hold patterns. Bend has no mutual recursion, so the expression
# parser drives: ExtendedParser.parse_expr_go reads a pattern one element at a
# time. Each step here reads up to the next element's properties (step_element),
# the expression parser reads its properties and predicate, and element_close
# takes it from there, until the pattern ends (step_done). Nothing here recurses.

# the pattern around the element being read
type CypherPatternBuild is Data:
  pattern_build{
    many: Bool,
    parts: List<&2, A.CypherPatternPart>,
    name: Maybe<&2, String>,
    shortest: Maybe<&2, Bool>,
    chain: Maybe<&2, A.CypherPatternChain>,
  }
# many: comma-separated parts are allowed (in clauses, not in expressions)
# parts: the finished parts, last first
# name: the variable of the part being read (p = ...)
# shortest: the part is inside shortestPath( (False) or allShortestPaths( (True)
# chain: the part's chain so far, its segments last first

# a node or relationship, read up to its properties
type CypherPatternElement is Data:
  element_node{
    incoming: Maybe<&2, A.CypherRelationshipPattern>,
    variable: Maybe<&2, String>,
    labels: List<&2, String>,
  }
  element_relationship{
    left_arrow: Bool,
    variable: Maybe<&2, String>,
    kinds: List<&2, String>,
    range: A.CypherRange,
  }
# incoming: the relationship before the node (None for a chain's first node)

type CypherPatternStep is Data:
  step_element{build: CypherPatternBuild, element: CypherPatternElement}
  step_done{pattern: A.CypherPattern}

def peek_next_token(state: P.CypherParseState) -> T.CypherToken:
  match state:
    case P.cypher_parse_state{tokens, _, fallback_offset}:
      match tokens:
        case _ <> rest:
          match rest:
            case Nil{}:
              P.eof_token(fallback_offset)
            case token <> _:
              token
        case Nil{}:
          P.eof_token(fallback_offset)

def parse_labels_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, String>,
  current: Maybe<&2, String>,
  colon: Bool
) -> P.CypherParse<List<&2, String>>:
  match fuel:
    case 0n:
      P.parse_error{"label fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match current:
        case None{}:
          P.parse_bind(
            String,
            List<&2, String>,
            P.parse_schema_name(state),
            +label => +next_state =>
              parse_labels_go(
                next_fuel,
                next_state,
                label <> acc,
                Some{label},
                Bool.or(
                  P.token_has_symbol(P.peek_token(next_state), T.symbol_colon{}),
                  P.token_has_symbol(P.peek_token(next_state), T.symbol_pipe{})
                )
              )
          )
        case Some{_}:
          match colon:
            case True{}:
              # after ':' or '|' (and a ':' after a '|': [:T|:U] is also [:T|U])
              +next_state = P.advance_state(state)
              +after = Bool.pick(
                P.CypherParseState,
                Bool.and(P.token_has_symbol(P.peek_token(state), T.symbol_pipe{}), P.token_has_symbol(P.peek_token(next_state), T.symbol_colon{})),
                P.advance_state(next_state),
                next_state
              )
              parse_labels_go(next_fuel, after, acc, None{}, False{})
            case False{}:
              P.parse_ok{List.reverse(&2, String, acc), state}

def labels_fuel(state: P.CypherParseState) -> Nat:
  # fuel only makes the parse provably terminate: a constant (counting tokens each time was quadratic)
  1073741824n

def parse_labels_colon(
  colon: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, String>>:
  match colon:
    case True{}:
      parse_labels_go(labels_fuel(state), P.advance_state(state), Nil{}, None{}, False{})
    case False{}:
      P.parse_ok{Nil{}, state}

def parse_labels(
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, String>>:
  parse_labels_colon(
    P.token_has_symbol(P.peek_token(state), T.symbol_colon{}),
    state
  )

def parse_node_variable(
  result: Maybe<&2, String>,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, String>>:
  match result:
    case Some{value}:
      P.parse_ok{Some{value}, P.advance_state(state)}
    case None{}:
      P.parse_ok{None{}, state}

def range_max_with_minimum(
  +value: U32,
  +minimum: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match minimum:
    case Some{_}:
      # a maximum below the minimum is legal and matches nothing (*2..1)
      P.parse_ok{A.range_bounds{minimum, Some{value}}, P.advance_state(state)}
    case None{}:
      P.parse_ok{A.range_bounds{minimum, Some{value}}, P.advance_state(state)}

def range_max_result(
  result: Maybe<&2, U32>,
  minimum: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match result:
    case Some{value}:
      range_max_with_minimum(value, minimum, state)
    case None{}:
      P.parse_error{"invalid relationship range", P.current_offset(state)}

def range_bounds_max(
  token: T.CypherToken,
  +minimum: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match token:
    case T.cypher_token{T.token_integer{text}, _, _}:
      range_max_result(U32.read(text), minimum, state)
    case _:
      P.parse_ok{A.range_bounds{minimum, None{}}, state}

def range_after_dot_dot(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  range_bounds_max(token, None{}, state)

def range_exact_after_token(
  token: T.CypherToken,
  +value: U32,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
      +next_state = P.advance_state(state)
      range_bounds_max(P.peek_token(next_state), Some{value}, next_state)
    case _:
      P.parse_ok{A.range_exact{value}, state}

def range_exact_after_value(
  value: U32,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  range_exact_after_token(P.peek_token(state), value, state)

def range_exact_after_result(
  result: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match result:
    case Some{value}:
      range_exact_after_value(value, P.advance_state(state))
    case None{}:
      P.parse_error{"invalid relationship range", P.current_offset(state)}

def range_after_star(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match token:
    case T.cypher_token{T.token_integer{text}, _, _}:
      range_exact_after_result(U32.read(text), state)
    case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
      +next_state = P.advance_state(state)
      range_after_dot_dot(P.peek_token(next_state), next_state)
    case _:
      P.parse_ok{A.range_bounds{None{}, None{}}, state}

def parse_relationship_star(
  star: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match star:
    case True{}:
      +after_star = P.advance_state(state)
      range_after_star(P.peek_token(after_star), after_star)
    case False{}:
      P.parse_ok{A.range_none{}, state}

def parse_relationship_range(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  parse_relationship_star(
    P.token_has_symbol(P.peek_token(state), T.symbol_star{}),
    state
  )

def relationship_start(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_dash_dash{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_minus{}}, _, _}:
      True{}
    case _:
      False{}

def relationship_dash(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_minus{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_dash_dash{}}, _, _}:
      True{}
    case _:
      False{}

def expect_relationship_dash_result(
  matches: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<Unit>:
  match matches:
    case True{}:
      P.parse_ok{Unit{}, P.advance_state(state)}
    case False{}:
      P.parse_error{"expected relationship dash", P.current_offset(state)}

def expect_relationship_dash(
  +state: P.CypherParseState
) -> P.CypherParse<Unit>:
  expect_relationship_dash_result(relationship_dash(P.peek_token(state)), state)

def named_pattern_start(
  token: T.CypherToken,
  next_token: T.CypherToken
) -> Bool:
  match token next_token:
    case T.cypher_token{T.token_identifier{_}, _, _} T.cypher_token{T.token_symbol{T.symbol_eq{}}, _, _}:
      True{}
    case T.cypher_token{T.token_backtick_identifier{_}, _, _} T.cypher_token{T.token_symbol{T.symbol_eq{}}, _, _}:
      True{}
    case _ _:
      False{}

# --- shortestPath(...) / allShortestPaths(...) ----------------------------------

# Some{all} when the state is at shortestPath( (all: False) or allShortestPaths( (all: True)

def shortest_kind(+name: String) -> Maybe<&2, Bool>:
  +lower = String.to_lower(name)
  Bool.pick(
    Maybe<&2, Bool>,
    String.eq(lower, "shortestpath"),
    Some{False{}},
    Bool.pick(Maybe<&2, Bool>, String.eq(lower, "allshortestpaths"), Some{True{}}, None{})
  )

def shortest_start(state: P.CypherParseState) -> Maybe<&2, Bool>:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      match tokens:
        case T.cypher_token{T.token_identifier{name}, _, _} <> T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _} <> _:
          shortest_kind(name)
        case _:
          None{}

def chain_part(variable: Maybe<&2, String>, chain: A.CypherPatternChain) -> A.CypherPatternPart:
  match variable:
    case None{}:
      A.pattern_part_anonymous{chain}
    case Some{name}:
      A.pattern_part_named{name, chain}

# the chain of a part, named or not, plain or inside shortestPath(...)

# --- Elements ------------------------------------------------------------------

# at '(': the node's variable and labels
def node_open(
  +state: P.CypherParseState,
  build: CypherPatternBuild,
  incoming: Maybe<&2, A.CypherRelationshipPattern>
) -> P.CypherParse<CypherPatternStep>:
  P.parse_bind(
    Unit,
    CypherPatternStep,
    P.expect_symbol(state, T.symbol_lparen{}),
    _ => +after_open =>
      P.parse_bind(
        Maybe<&2, String>,
        CypherPatternStep,
        parse_node_variable(P.token_identifier(P.peek_token(after_open)), after_open),
        variable => +after_variable =>
          P.parse_map(
            List<&2, String>,
            CypherPatternStep,
            parse_labels(after_variable),
            labels => step_element{build, element_node{incoming, variable, labels}}
          )
      )
  )

def relationship_leading(left_arrow: Bool, +state: P.CypherParseState) -> P.CypherParse<Unit>:
  match left_arrow:
    case True{}:
      P.parse_ok{Unit{}, P.advance_state(state)}
    case False{}:
      expect_relationship_dash(state)

# at '<-[' or '-[': the relationship's variable, kinds and range
def relationship_open(
  +state: P.CypherParseState,
  build: CypherPatternBuild,
  +left_arrow: Bool
) -> P.CypherParse<CypherPatternStep>:
  P.parse_bind(
    Unit,
    CypherPatternStep,
    relationship_leading(left_arrow, state),
    _ => +after_leading =>
      P.parse_bind(
        Unit,
        CypherPatternStep,
        P.expect_symbol(after_leading, T.symbol_lbracket{}),
        _ => +after_open =>
          P.parse_bind(
            Maybe<&2, String>,
            CypherPatternStep,
            parse_node_variable(P.token_identifier(P.peek_token(after_open)), after_open),
            variable => +after_variable =>
              P.parse_bind(
                List<&2, String>,
                CypherPatternStep,
                parse_labels(after_variable),
                kinds => +after_kinds =>
                  P.parse_map(
                    A.CypherRange,
                    CypherPatternStep,
                    parse_relationship_range(after_kinds),
                    range => step_element{build, element_relationship{left_arrow, variable, kinds, range}}
                  )
              )
          )
      )
  )

# -->, <--, --, <--> (no brackets)
def bare_relationship(direction: A.CypherDirection) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{direction, None{}, Nil{}, A.range_none{}, None{}, None{}}

# after a node, at a relationship
def relationship_next(
  token: T.CypherToken,
  next_token: T.CypherToken,
  +state: P.CypherParseState,
  build: CypherPatternBuild
) -> P.CypherParse<CypherPatternStep>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, _, _}:
      node_open(P.advance_state(state), build, Some{bare_relationship(A.direction_right{})})
    case T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, _, _}:
      match next_token:
        case T.cypher_token{T.token_symbol{T.symbol_lbracket{}}, _, _}:
          relationship_open(state, build, True{})
        case T.cypher_token{T.token_symbol{T.symbol_gt{}}, _, _}:
          # <--> (lexed as <-- and >): either direction
          node_open(P.advance_state(P.advance_state(state)), build, Some{bare_relationship(A.direction_both{})})
        case _:
          node_open(P.advance_state(state), build, Some{bare_relationship(A.direction_left{})})
    case T.cypher_token{T.token_symbol{T.symbol_dash_dash{}}, _, _}:
      match next_token:
        case T.cypher_token{T.token_symbol{T.symbol_lbracket{}}, _, _}:
          relationship_open(state, build, False{})
        case _:
          node_open(P.advance_state(state), build, Some{bare_relationship(A.direction_none{})})
    case _:
      relationship_open(state, build, False{})

# --- Parts ---------------------------------------------------------------------

def part_open_chain(
  shortest: Maybe<&2, Bool>,
  +state: P.CypherParseState,
  many: Bool,
  parts: List<&2, A.CypherPatternPart>,
  name: Maybe<&2, String>
) -> P.CypherParse<CypherPatternStep>:
  match shortest:
    case Some{all}:
      # past shortestPath(
      node_open(P.advance_state(P.advance_state(state)), pattern_build{many, parts, name, Some{all}, None{}}, None{})
    case None{}:
      node_open(state, pattern_build{many, parts, name, None{}, None{}}, None{})

def part_open_named(
  named: Bool,
  +state: P.CypherParseState,
  many: Bool,
  parts: List<&2, A.CypherPatternPart>
) -> P.CypherParse<CypherPatternStep>:
  match named:
    case True{}:
      P.parse_bind(
        String,
        CypherPatternStep,
        P.parse_identifier(state),
        variable => +after_variable =>
          P.parse_bind(
            Unit,
            CypherPatternStep,
            P.expect_symbol(after_variable, T.symbol_eq{}),
            _ => +after_equal =>
              part_open_chain(shortest_start(after_equal), after_equal, many, parts, Some{variable})
          )
      )
    case False{}:
      part_open_chain(shortest_start(state), state, many, parts, None{})

def part_open(
  +state: P.CypherParseState,
  many: Bool,
  parts: List<&2, A.CypherPatternPart>
) -> P.CypherParse<CypherPatternStep>:
  part_open_named(named_pattern_start(P.peek_token(state), peek_next_token(state)), state, many, parts)

def parts_next(
  comma: Bool,
  +state: P.CypherParseState,
  parts: List<&2, A.CypherPatternPart>
) -> P.CypherParse<CypherPatternStep>:
  match comma:
    case True{}:
      part_open(P.advance_state(state), True{}, parts)
    case False{}:
      P.parse_ok{step_done{A.cypher_pattern{List.reverse(&2, A.CypherPatternPart, parts)}}, state}

def part_close(
  shortest: Maybe<&2, Bool>,
  name: Maybe<&2, String>,
  chain: A.CypherPatternChain,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternPart>:
  match shortest:
    case Some{all}:
      P.parse_map(
        Unit,
        A.CypherPatternPart,
        P.expect_symbol(state, T.symbol_rparen{}),
        _ => A.pattern_part_shortest{name, all, chain}
      )
    case None{}:
      P.parse_ok{chain_part(name, chain), state}

# after a node that no relationship follows: the part ends
def part_end(+state: P.CypherParseState, build: CypherPatternBuild) -> P.CypherParse<CypherPatternStep>:
  match build:
    case pattern_build{+many, parts, name, shortest, chain}:
      match chain:
        case Some{A.cypher_pattern_chain{start, segments}}:
          P.parse_bind(
            A.CypherPatternPart,
            CypherPatternStep,
            part_close(
              shortest,
              name,
              A.cypher_pattern_chain{start, List.reverse(&2, A.CypherRelationshipSegment, segments)},
              state
            ),
            part => +after_part =>
              parts_next(
                Bool.and(many, P.token_has_symbol(P.peek_token(after_part), T.symbol_comma{})),
                after_part,
                part <> parts
              )
          )
        case None{}:
          P.parse_error{"internal pattern parser error", P.current_offset(state)}

def relationship_or_end(
  more: Bool,
  +state: P.CypherParseState,
  build: CypherPatternBuild
) -> P.CypherParse<CypherPatternStep>:
  match more:
    case True{}:
      relationship_next(P.peek_token(state), peek_next_token(state), state, build)
    case False{}:
      part_end(state, build)

def chain_with(
  chain: Maybe<&2, A.CypherPatternChain>,
  incoming: Maybe<&2, A.CypherRelationshipPattern>,
  node: A.CypherNodePattern
) -> A.CypherPatternChain:
  match chain incoming:
    case Some{A.cypher_pattern_chain{start, segments}} Some{relationship}:
      A.cypher_pattern_chain{start, A.cypher_relationship_segment{relationship, node} <> segments}
    case _ _:
      A.cypher_pattern_chain{node, Nil{}}

def build_with_node(
  build: CypherPatternBuild,
  incoming: Maybe<&2, A.CypherRelationshipPattern>,
  node: A.CypherNodePattern
) -> CypherPatternBuild:
  match build:
    case pattern_build{many, parts, name, shortest, chain}:
      pattern_build{many, parts, name, shortest, Some{chain_with(chain, incoming, node)}}

# past ']': ']->' or ']-'
def relationship_end(
  arrow: Bool,
  +left_arrow: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherDirection>:
  match arrow:
    case True{}:
      P.parse_ok{
        Bool.pick(A.CypherDirection, left_arrow, A.direction_both{}, A.direction_right{}),
        P.advance_state(state),
      }
    case False{}:
      P.parse_map(
        Unit,
        A.CypherDirection,
        expect_relationship_dash(state),
        _ => Bool.pick(A.CypherDirection, left_arrow, A.direction_left{}, A.direction_none{})
      )

# --- Steps ---------------------------------------------------------------------

# a pattern; many: comma-separated parts allowed
def pattern_begin(+state: P.CypherParseState, many: Bool) -> P.CypherParse<CypherPatternStep>:
  part_open(state, many, Nil{})

# an element, its properties and predicate read: at its ')' or ']'
def element_close(
  +state: P.CypherParseState,
  build: CypherPatternBuild,
  element: CypherPatternElement,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>
) -> P.CypherParse<CypherPatternStep>:
  match element:
    case element_node{incoming, variable, labels}:
      P.parse_bind(
        Unit,
        CypherPatternStep,
        P.expect_symbol(state, T.symbol_rparen{}),
        _ => +after_close =>
          relationship_or_end(
            relationship_start(P.peek_token(after_close)),
            after_close,
            build_with_node(build, incoming, A.cypher_node_pattern{variable, labels, properties, predicate})
          )
      )
    case element_relationship{+left_arrow, variable, kinds, range}:
      P.parse_bind(
        Unit,
        CypherPatternStep,
        P.expect_symbol(state, T.symbol_rbracket{}),
        _ => +after_close =>
          P.parse_bind(
            A.CypherDirection,
            CypherPatternStep,
            relationship_end(
              P.token_has_symbol(P.peek_token(after_close), T.symbol_arrow_right{}),
              left_arrow,
              after_close
            ),
            direction => +after_end =>
              node_open(
                after_end,
                build,
                Some{A.cypher_relationship_pattern{direction, variable, kinds, range, properties, predicate}}
              )
          )
      )

# EXISTS ( pattern ): at EXISTS
def exists_begin(+state: P.CypherParseState) -> P.CypherParse<CypherPatternStep>:
  P.parse_bind(
    Unit,
    CypherPatternStep,
    P.expect_symbol(P.advance_state(state), T.symbol_lparen{}),
    _ => +after_open => pattern_begin(after_open, False{})
  )

def exists_end(result: P.CypherParse<A.CypherPattern>) -> P.CypherParse<A.CypherExpr>:
  P.parse_bind(
    A.CypherPattern,
    A.CypherExpr,
    result,
    pattern => +state =>
      P.parse_map(Unit, A.CypherExpr, P.expect_symbol(state, T.symbol_rparen{}), _ => A.expr_exists{pattern})
  )

# --- Pattern comprehensions ------------------------------------------------------

def pattern_chain_start(chain: A.CypherPatternChain) -> A.CypherNodePattern:
  match chain:
    case A.cypher_pattern_chain{start, _}:
      start

def pattern_start_node(pattern: A.CypherPattern) -> A.CypherNodePattern:
  match pattern:
    case A.cypher_pattern{parts}:
      match parts:
        case Nil{}:
          A.cypher_node_pattern{None{}, Nil{}, None{}, None{}}
        case part <> _:
          match part:
            case A.pattern_part_anonymous{chain}:
              pattern_chain_start(chain)
            case A.pattern_part_named{_, chain}:
              pattern_chain_start(chain)
            case A.pattern_part_shortest{_, _, chain}:
              pattern_chain_start(chain)

def pattern_node_variable(node: A.CypherNodePattern) -> String:
  match node:
    case A.cypher_node_pattern{variable, _, _, _}:
      match variable:
        case Some{name}:
          name
        case None{}:
          ""

# a pattern comprehension's variable: its first node's
def pattern_comprehension_variable(pattern: A.CypherPattern) -> String:
  pattern_node_variable(pattern_start_node(pattern))
