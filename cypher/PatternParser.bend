import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./ExtendedParser.bend as E

# Graph-pattern and MATCH-clause parser.
#
# Supports:
#   - node variables and label lists
#   - relationship variables, kinds, directions, and exact/unbounded ranges
#   - anonymous and named pattern parts
#   - comma-separated patterns
#   - MATCH and OPTIONAL MATCH
#   - WHERE expressions using the core expression parser

type CypherRelationshipParts is Data:
  cypher_relationship_parts{
    variable: Maybe<&2, String>,
    kinds: List<&2, String>,
    range: A.CypherRange,
    properties: Maybe<&2, A.CypherExpr>,
    predicate: Maybe<&2, A.CypherExpr>,
  }

def parsed_value(
  A: Data,
  result: P.CypherParse<A>
) -> Maybe<&2, A>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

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

# --- Labels ------------------------------------------------------------------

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

def expression_fuel(state: P.CypherParseState) -> Nat:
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

def parse_pattern_is_properties(
  has_properties: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match has_properties:
    case True{}:
      P.parse_map(
        A.CypherExpr,
        Maybe<&2, A.CypherExpr>,
        E.parse_extended_expression(state, expression_fuel(state)),
        value => Some{value}
      )
    case False{}:
      P.parse_ok{None{}, state}

def parse_pattern_properties(
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  parse_pattern_is_properties(
    P.token_has_symbol(P.peek_token(state), T.symbol_lbrace{}),
    state
  )

def parse_pattern_is_predicate(
  has_where: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match has_where:
    case True{}:
      +after_where = P.advance_state(state)
      P.parse_bind(
        A.CypherExpr,
        Maybe<&2, A.CypherExpr>,
        E.parse_extended_expression(after_where, expression_fuel(after_where)),
        expression => +next_state => P.parse_ok{Some{expression}, next_state}
      )
    case False{}:
      P.parse_ok{None{}, state}

def parse_pattern_predicate(
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  parse_pattern_is_predicate(
    P.token_has_keyword(P.peek_token(state), T.keyword_where{}),
    state
  )

# --- Node patterns -----------------------------------------------------------

def parse_node_variable(
  result: Maybe<&2, String>,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, String>>:
  match result:
    case Some{value}:
      P.parse_ok{Some{value}, P.advance_state(state)}
    case None{}:
      P.parse_ok{None{}, state}

def parse_node_pattern(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherNodePattern>:
  P.parse_bind(
    Unit,
    A.CypherNodePattern,
    P.expect_symbol(state, T.symbol_lparen{}),
    _ => +after_open =>
      P.parse_bind(
        Maybe<&2, String>,
        A.CypherNodePattern,
        parse_node_variable(P.token_identifier(P.peek_token(after_open)), after_open),
        variable => +after_variable =>
          P.parse_bind(
            List<&2, String>,
            A.CypherNodePattern,
            parse_labels(after_variable),
            labels => +after_labels =>
              P.parse_bind(
                Maybe<&2, A.CypherExpr>,
                A.CypherNodePattern,
                parse_pattern_properties(after_labels),
                properties => +after_properties =>
                  P.parse_bind(
                    Maybe<&2, A.CypherExpr>,
                    A.CypherNodePattern,
                    parse_pattern_predicate(after_properties),
                    predicate => +after_predicate =>
                      P.parse_bind(
                        Unit,
                        A.CypherNodePattern,
                        P.expect_symbol(after_predicate, T.symbol_rparen{}),
                        _ => +after_close =>
                          P.parse_ok{
                            A.cypher_node_pattern{variable, labels, properties, predicate},
                            after_close,
                          }
                      )
                  )
              )
          )
      )
  )

# --- Relationship patterns ---------------------------------------------------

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

def parse_relationship_parts(
  +state: P.CypherParseState
) -> P.CypherParse<CypherRelationshipParts>:
  P.parse_bind(
    Unit,
    CypherRelationshipParts,
    P.expect_symbol(state, T.symbol_lbracket{}),
    _ => +after_open =>
      P.parse_bind(
        Maybe<&2, String>,
        CypherRelationshipParts,
        parse_node_variable(P.token_identifier(P.peek_token(after_open)), after_open),
        variable => +after_variable =>
          P.parse_bind(
            List<&2, String>,
            CypherRelationshipParts,
            parse_labels(after_variable),
            kinds => +after_kinds =>
              P.parse_bind(
                A.CypherRange,
                CypherRelationshipParts,
                parse_relationship_range(after_kinds),
                range => +after_range =>
                  P.parse_bind(
                    Maybe<&2, A.CypherExpr>,
                    CypherRelationshipParts,
                    parse_pattern_properties(after_range),
                    properties => +after_properties =>
                      P.parse_bind(
                        Maybe<&2, A.CypherExpr>,
                        CypherRelationshipParts,
                        parse_pattern_predicate(after_properties),
                        predicate => +after_predicate =>
                          P.parse_bind(
                            Unit,
                            CypherRelationshipParts,
                            P.expect_symbol(after_predicate, T.symbol_rbracket{}),
                            _ => +after_close =>
                              P.parse_ok{
                                cypher_relationship_parts{
                                  variable,
                                  kinds,
                                  range,
                                  properties,
                                  predicate,
                                },
                                after_close,
                              }
                          )
                      )
                  )
              )
          )
      )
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

def parse_relationship_leading(
  left_arrow: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<CypherRelationshipParts>:
  match left_arrow:
    case True{}:
      parse_relationship_parts(P.advance_state(state))
    case False{}:
      P.parse_bind(
        Unit,
        CypherRelationshipParts,
        expect_relationship_dash(state),
        _ => +after_minus => parse_relationship_parts(after_minus)
      )

def parse_relationship_arrow(
  arrow: Bool,
  parts: CypherRelationshipParts,
  left_arrow: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRelationshipPattern>:
  match arrow parts:
    case True{} cypher_relationship_parts{variable, kinds, range, properties, predicate}:
      +after_arrow = P.advance_state(state)
      +direction = Bool.pick(
        A.CypherDirection,
        left_arrow,
        A.direction_both{},
        A.direction_right{}
      )
      P.parse_ok{
        A.cypher_relationship_pattern{
          direction,
          variable,
          kinds,
          range,
          properties,
          predicate,
        },
        after_arrow,
      }
    case False{} cypher_relationship_parts{variable, kinds, range, properties, predicate}:
      P.parse_bind(
        Unit,
        A.CypherRelationshipPattern,
        expect_relationship_dash(state),
        _ => +after_minus =>
          +direction = Bool.pick(
            A.CypherDirection,
            left_arrow,
            A.direction_left{},
            A.direction_none{}
          )
          P.parse_ok{
            A.cypher_relationship_pattern{
              direction,
              variable,
              kinds,
              range,
              properties,
              predicate,
            },
            after_minus,
          }
      )

def parse_relationship_trailing(
  parts: CypherRelationshipParts,
  left_arrow: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRelationshipPattern>:
  parse_relationship_arrow(
    P.token_has_symbol(P.peek_token(state), T.symbol_arrow_right{}),
    parts,
    left_arrow,
    state
  )

def parse_bracket_relationship_pattern(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRelationshipPattern>:
  +left_arrow = P.token_has_symbol(P.peek_token(state), T.symbol_arrow_left{})
  P.parse_bind(
    CypherRelationshipParts,
    A.CypherRelationshipPattern,
    parse_relationship_leading(left_arrow, state),
    parts => +next_state => parse_relationship_trailing(parts, left_arrow, next_state)
  )

def parse_bare_relationship(
  direction: A.CypherDirection,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRelationshipPattern>:
  P.parse_ok{
    A.cypher_relationship_pattern{
      direction,
      None{},
      Nil{},
      A.range_none{},
      None{},
      None{},
    },
    P.advance_state(state),
  }

def arrow_has_bracket(
  token: T.CypherToken,
  next_token: T.CypherToken
) -> Bool:
  match token next_token:
    case T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, _, _} T.cypher_token{T.token_symbol{T.symbol_lbracket{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_dash_dash{}}, _, _} T.cypher_token{T.token_symbol{T.symbol_lbracket{}}, _, _}:
      True{}
    case _ _:
      False{}

def parse_relationship_pattern_token(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRelationshipPattern>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, _, _}:
      parse_bare_relationship(A.direction_right{}, state)
    case T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, _, _}:
      Bool.pick(
        P.CypherParse<A.CypherRelationshipPattern>,
        arrow_has_bracket(token, peek_next_token(state)),
        parse_bracket_relationship_pattern(state),
        Bool.pick(
          P.CypherParse<A.CypherRelationshipPattern>,
          P.token_has_symbol(peek_next_token(state), T.symbol_gt{}),
          # <--> (lexed as <-- and >): either direction
          parse_bare_relationship(A.direction_both{}, P.advance_state(state)),
          parse_bare_relationship(A.direction_left{}, state)
        )
      )
    case T.cypher_token{T.token_symbol{T.symbol_dash_dash{}}, _, _}:
      Bool.pick(
        P.CypherParse<A.CypherRelationshipPattern>,
        arrow_has_bracket(token, peek_next_token(state)),
        parse_bracket_relationship_pattern(state),
        parse_bare_relationship(A.direction_none{}, state)
      )
    case _:
      parse_bracket_relationship_pattern(state)

def parse_relationship_pattern(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRelationshipPattern>:
  parse_relationship_pattern_token(P.peek_token(state), state)

# --- Pattern chains ----------------------------------------------------------

def parse_chain_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  start: A.CypherNodePattern,
  +acc: List<&2, A.CypherRelationshipSegment>,
  is_relationship: Bool
) -> P.CypherParse<A.CypherPatternChain>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match is_relationship:
        case False{}:
          P.parse_ok{
            A.cypher_pattern_chain{
              start,
              List.reverse(&2, A.CypherRelationshipSegment, acc),
            },
            state,
          }
        case True{}:
          P.parse_bind(
            A.CypherRelationshipPattern,
            A.CypherPatternChain,
            parse_relationship_pattern(state),
            relationship => +after_relationship =>
              P.parse_bind(
                A.CypherNodePattern,
                A.CypherPatternChain,
                parse_node_pattern(after_relationship),
                node => +after_node =>
                  parse_chain_go(
                    next_fuel,
                    after_node,
                    start,
                    A.cypher_relationship_segment{relationship, node} <> acc,
                    relationship_start(P.peek_token(after_node))
                  )
              )
          )

def parse_chain_segments(
  +state: P.CypherParseState,
  start: A.CypherNodePattern,
  +acc: List<&2, A.CypherRelationshipSegment>
) -> P.CypherParse<A.CypherPatternChain>:
  parse_chain_go(
    labels_fuel(state),
    state,
    start,
    acc,
    relationship_start(P.peek_token(state))
  )

def parse_pattern_chain(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternChain>:
  P.parse_bind(
    A.CypherNodePattern,
    A.CypherPatternChain,
    parse_node_pattern(state),
    start => +next_state => parse_chain_segments(next_state, start, Nil{})
  )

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

def parse_shortest_chain(
  +variable: Maybe<&2, String>,
  +all: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternPart>:
  P.parse_bind(
    A.CypherPatternChain,
    A.CypherPatternPart,
    parse_pattern_chain(P.advance_state(P.advance_state(state))),
    chain => +after_chain =>
      P.parse_bind(
        Unit,
        A.CypherPatternPart,
        P.expect_symbol(after_chain, T.symbol_rparen{}),
        _ => +next_state => P.parse_ok{A.pattern_part_shortest{variable, all, chain}, next_state}
      )
  )

def chain_part(variable: Maybe<&2, String>, chain: A.CypherPatternChain) -> A.CypherPatternPart:
  match variable:
    case None{}:
      A.pattern_part_anonymous{chain}
    case Some{name}:
      A.pattern_part_named{name, chain}

# the chain of a part, named or not, plain or inside shortestPath(...)
def parse_part_chain(
  +variable: Maybe<&2, String>,
  kind: Maybe<&2, Bool>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternPart>:
  match kind:
    case Some{all}:
      parse_shortest_chain(variable, all, state)
    case None{}:
      P.parse_map(
        A.CypherPatternChain,
        A.CypherPatternPart,
        parse_pattern_chain(state),
        chain => chain_part(variable, chain)
      )

def parse_named_pattern_part(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternPart>:
  P.parse_bind(
    String,
    A.CypherPatternPart,
    P.parse_identifier(state),
    variable => +after_variable =>
      P.parse_bind(
        Unit,
        A.CypherPatternPart,
        P.expect_symbol(after_variable, T.symbol_eq{}),
        _ => +after_equal => parse_part_chain(Some{variable}, shortest_start(after_equal), after_equal)
      )
  )

def parse_anonymous_pattern_part(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternPart>:
  parse_part_chain(None{}, shortest_start(state), state)

def parse_pattern_part_start(
  named: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternPart>:
  match named:
    case True{}:
      parse_named_pattern_part(state)
    case False{}:
      parse_anonymous_pattern_part(state)

def parse_pattern_part(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPatternPart>:
  parse_pattern_part_start(
    named_pattern_start(P.peek_token(state), peek_next_token(state)),
    state
  )

def parse_pattern_parts_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherPatternPart>,
  current: Maybe<&2, A.CypherPatternPart>,
  comma: Bool
) -> P.CypherParse<A.CypherPattern>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match current:
        case None{}:
          P.parse_bind(
            A.CypherPatternPart,
            A.CypherPattern,
            parse_pattern_part(state),
            +part => +next_state =>
              parse_pattern_parts_go(
                next_fuel,
                next_state,
                part <> acc,
                Some{part},
                P.token_has_symbol(P.peek_token(next_state), T.symbol_comma{})
              )
          )
        case Some{_}:
          match comma:
            case True{}:
              +next_state = P.advance_state(state)
              parse_pattern_parts_go(next_fuel, next_state, acc, None{}, False{})
            case False{}:
              P.parse_ok{
                A.cypher_pattern{List.reverse(&2, A.CypherPatternPart, acc)},
                state,
              }

def parse_pattern_parts(
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherPatternPart>
) -> P.CypherParse<A.CypherPattern>:
  parse_pattern_parts_go(labels_fuel(state), state, acc, None{}, False{})

def parse_pattern(+state: P.CypherParseState) -> P.CypherParse<A.CypherPattern>:
  parse_pattern_parts(state, Nil{})

# --- MATCH clauses -----------------------------------------------------------

def parse_match_optional(
  optional: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<Unit>:
  match optional:
    case True{}:
      P.parse_bind(
        Unit,
        Unit,
        P.expect_keyword(P.advance_state(state), T.keyword_match{}),
        _ => +after_match => P.parse_ok{Unit{}, after_match}
      )
    case False{}:
      P.expect_keyword(state, T.keyword_match{})

def parse_match_is_where(
  has_where: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match has_where:
    case True{}:
      +after_where = P.advance_state(state)
      P.parse_bind(
        A.CypherExpr,
        Maybe<&2, A.CypherExpr>,
        E.parse_extended_expression(after_where, 4096n),
        expr => +next_state => P.parse_ok{Some{expr}, next_state}
      )
    case False{}:
      P.parse_ok{None{}, state}

def parse_match_where(
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  parse_match_is_where(
    P.token_has_keyword(P.peek_token(state), T.keyword_where{}),
    state
  )

def match_clause_of(+mandatory: Bool, +optional: Bool, +pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>) -> A.CypherReadingClause:
  Bool.pick(A.CypherReadingClause, mandatory, A.clause_mandatory_match{pattern, where_expr}, A.clause_match{optional, pattern, where_expr})

def parse_match_clause(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  +mandatory = P.token_is_word(P.peek_token(state), "mandatory")
  +optional = Bool.or(mandatory, P.token_has_keyword(P.peek_token(state), T.keyword_optional{}))
  P.parse_bind(
    Unit,
    A.CypherReadingClause,
    parse_match_optional(optional, state),
    _ => +after_match =>
      P.parse_bind(
        A.CypherPattern,
        A.CypherReadingClause,
        parse_pattern(after_match),
        pattern => +after_pattern =>
          P.parse_bind(
            Maybe<&2, A.CypherExpr>,
            A.CypherReadingClause,
            parse_match_where(after_pattern),
            where_expr => +after_where =>
              P.parse_ok{
                match_clause_of(mandatory, Bool.and(optional, Bool.not(mandatory)), pattern, where_expr),
                after_where,
              }
          )
      )
  )

def parse_match_end_token(
  token: T.CypherToken,
  clause: A.CypherReadingClause,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{clause, state}
    case _:
      P.parse_error{"unexpected token after MATCH", P.current_offset(state)}

def parse_match_end(
  clause: A.CypherReadingClause,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  parse_match_end_token(P.peek_token(state), clause, state)

def parse_match_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<A.CypherReadingClause>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +state : P.CypherParseState = P.cypher_parse_state{tokens, 0, fallback}
      P.parse_bind(
        A.CypherReadingClause,
        A.CypherReadingClause,
        parse_match_clause(state),
        clause => +next_state => parse_match_end(clause, next_state)
      )

def parse_match_text(+text: String) -> P.CypherParse<A.CypherReadingClause>:
  parse_match_lex(L.lex(text), text)

# --- Laws --------------------------------------------------------------------

law parses_relationship_pattern:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a:Person)-[:KNOWS]->(b:Person)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  None{},
                  ["KNOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, ["Person"], None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_relationship_pattern():
  {==}

law parses_pipe_separated_relationship_kinds:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)-[r:KNOWS|HATES|FOLLOWS]->(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  Some{"r"},
                  ["KNOWS", "HATES", "FOLLOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_pipe_separated_relationship_kinds():
  {==}

law parses_optional_match_with_where:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "OPTIONAL MATCH (a)-[r:KNOWS*2]->(b) WHERE a.name = 'alpha'"
  )) == Some{
    A.clause_match{
      True{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  Some{"r"},
                  ["KNOWS"],
                  A.range_exact{2},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      Some{
        A.expr_binary{
          A.binary_eq{},
          A.expr_property{A.expr_variable{"a"}, "name"},
          A.expr_literal{A.cypher_string{"alpha"}},
        },
      },
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_optional_match_with_where():
  {==}

law parses_left_relationship:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)<-[:KNOWS]-(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_left{},
                  None{},
                  ["KNOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_left_relationship():
  {==}

law parses_node_properties_and_predicate:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a:Person {name: 'Ada'} WHERE a.age > 30)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              ["Person"],
              Some{
                A.expr_map{
                  [A.cypher_map_entry_expr{
                    "name",
                    A.expr_literal{A.cypher_string{"Ada"}},
                  }]
                }
              },
              Some{
                A.expr_binary{
                  A.binary_gt{},
                  A.expr_property{A.expr_variable{"a"}, "age"},
                  A.expr_literal{A.cypher_integer{30}},
                }
              },
            },
            Nil{},
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_node_properties_and_predicate():
  {==}

law parses_bounded_relationship_properties:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)-[r:KNOWS*1..3 {since: 2020} WHERE r.active]-(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_none{},
                  Some{"r"},
                  ["KNOWS"],
                  A.range_bounds{Some{1}, Some{3}},
                  Some{
                    A.expr_map{
                      [A.cypher_map_entry_expr{
                        "since",
                        A.expr_literal{A.cypher_integer{2020}},
                      }]
                    }
                  },
                  Some{A.expr_property{A.expr_variable{"r"}, "active"}},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_bounded_relationship_properties():
  {==}

law parses_named_pattern:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH p = (a)-->(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_named{
          "p",
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  None{},
                  Nil{},
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_named_pattern():
  {==}

law parses_bidirectional_relationship:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)<-[:KNOWS]->(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_both{},
                  None{},
                  ["KNOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_bidirectional_relationship():
  {==}

law parses_undirected_bare_relationship:
  {parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)--(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_none{},
                  None{},
                  Nil{},
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_undirected_bare_relationship():
  {==}

# a range whose maximum is below its minimum is legal; it matches nothing
law accepts_reversed_relationship_range:
  {Maybe.is_some(&2, A.CypherReadingClause, parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)-[*3..1]->(b)"
  ))) == True{} : Bool}

def accepts_reversed_relationship_range():
  {==}
