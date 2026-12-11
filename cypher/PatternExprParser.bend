import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P

# Standalone openCypher pattern-expression parser.
#
# This module deliberately does not import PatternParser or ExtendedParser.
# Pattern expressions, EXISTS expressions, and pattern comprehensions share the
# graph-pattern grammar here, while all embedded expressions use P.parse_expression.
# Every recursive parser is structurally fuel-first and the definitions form a DAG.

type CypherRelationshipParts is Data:
  cypher_relationship_parts{
    variable: Maybe<&2, String>,
    kinds: List<&2, String>,
    range: A.CypherRange,
    properties: Maybe<&2, A.CypherExpr>,
    predicate: Maybe<&2, A.CypherExpr>,
  }

type CypherPatternMapMode is Data:
  pattern_map_start{acc: List<&2, A.CypherMapEntryExpr>}
  pattern_map_key{acc: List<&2, A.CypherMapEntryExpr>}
  pattern_map_value{key: String, acc: List<&2, A.CypherMapEntryExpr>}
  pattern_map_value_after{
    result: P.CypherParse<A.CypherExpr>,
    key: String,
    acc: List<&2, A.CypherMapEntryExpr>,
  }
  pattern_map_separator{entry: A.CypherMapEntryExpr, acc: List<&2, A.CypherMapEntryExpr>}

# --- Shared helpers -----------------------------------------------------------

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

def parsed_value(
  A: Data,
  result: P.CypherParse<A>
) -> Maybe<&2, A>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

# --- Map properties -----------------------------------------------------------

def parse_pattern_map_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  mode: CypherPatternMapMode,
  +token: T.CypherToken
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"map fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match mode:
        case pattern_map_start{acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbrace{}}, _, _}:
              P.parse_ok{
                A.expr_map{List.reverse(&2, A.CypherMapEntryExpr, acc)},
                P.advance_state(state),
              }
            case _:
              parse_pattern_map_go(next_fuel, state, pattern_map_key{acc}, token)

        case pattern_map_key{acc}:
          P.parse_bind(
            String,
            A.CypherExpr,
            P.parse_schema_name(state),
            key => +next_state =>
              parse_pattern_map_go(
                next_fuel,
                next_state,
                pattern_map_value{key, acc},
                P.peek_token(next_state)
              )
          )

        case pattern_map_value{key, acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_colon{}}, _, _}:
              +after_colon = P.advance_state(state)
              parse_pattern_map_go(
                next_fuel,
                after_colon,
                pattern_map_value_after{
                  P.parse_expression(after_colon, next_fuel),
                  key,
                  acc,
                },
                P.peek_token(after_colon)
              )
            case _:
              P.parse_error{"expected ':' after map key", P.current_offset(state)}

        case pattern_map_value_after{result, key, acc}:
          match result:
            case P.parse_ok{value, +next_state}:
              +entry : A.CypherMapEntryExpr = A.cypher_map_entry_expr{key, value}
              parse_pattern_map_go(
                next_fuel,
                next_state,
                pattern_map_separator{entry, acc},
                P.peek_token(next_state)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case pattern_map_separator{entry, acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_comma{}}, _, _}:
              +after_comma = P.advance_state(state)
              parse_pattern_map_go(
                next_fuel,
                after_comma,
                pattern_map_key{entry <> acc},
                P.peek_token(after_comma)
              )
            case T.cypher_token{T.token_symbol{T.symbol_rbrace{}}, _, _}:
              P.parse_ok{
                A.expr_map{
                  List.reverse(&2, A.CypherMapEntryExpr, entry <> acc)
                },
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected ',' or '}'", P.current_offset(state)}

def parse_pattern_map(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  P.parse_bind(
    Unit,
    A.CypherExpr,
    P.expect_symbol(state, T.symbol_lbrace{}),
    _ => +after_open =>
      parse_pattern_map_go(
        fuel,
        after_open,
        pattern_map_start{Nil{}},
        P.peek_token(after_open)
      )
  )

def parse_pattern_is_properties(
  has_properties: Bool,
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match has_properties:
    case True{}:
      P.parse_map(
        A.CypherExpr,
        Maybe<&2, A.CypherExpr>,
        parse_pattern_map(state, fuel),
        value => Some{value}
      )
    case False{}:
      P.parse_ok{None{}, state}

def parse_pattern_properties(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  parse_pattern_is_properties(
    P.token_has_symbol(P.peek_token(state), T.symbol_lbrace{}),
    state,
    fuel
  )

# --- Labels and embedded WHERE predicates ------------------------------------

def parse_labels_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, String>,
  expect_label: Bool,
  colon: Bool
) -> P.CypherParse<List<&2, String>>:
  match fuel:
    case 0n:
      P.parse_error{"label fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match expect_label:
        case True{}:
          P.parse_bind(
            String,
            List<&2, String>,
            P.parse_schema_name(state),
            label => +next_state =>
              parse_labels_go(
                next_fuel,
                next_state,
                label <> acc,
                False{},
                Bool.or(
                  P.token_has_symbol(P.peek_token(next_state), T.symbol_colon{}),
                  P.token_has_symbol(P.peek_token(next_state), T.symbol_pipe{})
                )
              )
          )
        case False{}:
          match colon:
            case True{}:
              # after ':' or '|' (a ':' after a '|' too: [:T|:U] is [:T|U])
              +next_state = P.advance_state(state)
              +after = Bool.pick(
                P.CypherParseState,
                Bool.and(P.token_has_symbol(P.peek_token(state), T.symbol_pipe{}), P.token_has_symbol(P.peek_token(next_state), T.symbol_colon{})),
                P.advance_state(next_state),
                next_state
              )
              parse_labels_go(
                next_fuel,
                after,
                acc,
                True{},
                False{}
              )
            case False{}:
              P.parse_ok{List.reverse(&2, String, acc), state}

def parse_labels_colon(
  colon: Bool,
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, String>>:
  match colon:
    case True{}:
      parse_labels_go(fuel, P.advance_state(state), Nil{}, True{}, False{})
    case False{}:
      P.parse_ok{Nil{}, state}

def parse_labels(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, String>>:
  parse_labels_colon(
    P.token_has_symbol(P.peek_token(state), T.symbol_colon{}),
    state,
    fuel
  )

def parse_pattern_is_predicate(
  has_where: Bool,
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match has_where:
    case True{}:
      +after_where = P.advance_state(state)
      P.parse_bind(
        A.CypherExpr,
        Maybe<&2, A.CypherExpr>,
        P.parse_expression(after_where, fuel),
        expression => +next_state => P.parse_ok{Some{expression}, next_state}
      )
    case False{}:
      P.parse_ok{None{}, state}

def parse_pattern_predicate(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  parse_pattern_is_predicate(
    P.token_has_keyword(P.peek_token(state), T.keyword_where{}),
    state,
    fuel
  )

# --- Node patterns ------------------------------------------------------------

def parse_optional_identifier_result(
  result: Maybe<&2, String>,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, String>>:
  match result:
    case Some{value}:
      P.parse_ok{Some{value}, P.advance_state(state)}
    case None{}:
      P.parse_ok{None{}, state}

def parse_optional_identifier(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, String>>:
  parse_optional_identifier_result(P.token_identifier(token), state)

def parse_node_pattern(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherNodePattern>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        Unit,
        A.CypherNodePattern,
        P.expect_symbol(state, T.symbol_lparen{}),
        _ => +after_open =>
          P.parse_bind(
            Maybe<&2, String>,
            A.CypherNodePattern,
            parse_optional_identifier(P.peek_token(after_open), after_open),
            variable => +after_variable =>
              P.parse_bind(
                List<&2, String>,
                A.CypherNodePattern,
                parse_labels(after_variable, next_fuel),
                labels => +after_labels =>
                  P.parse_bind(
                    Maybe<&2, A.CypherExpr>,
                    A.CypherNodePattern,
                    parse_pattern_properties(after_labels, next_fuel),
                    properties => +after_properties =>
                      P.parse_bind(
                        Maybe<&2, A.CypherExpr>,
                        A.CypherNodePattern,
                        parse_pattern_predicate(after_properties, next_fuel),
                        predicate => +after_predicate =>
                          P.parse_bind(
                            Unit,
                            A.CypherNodePattern,
                            P.expect_symbol(after_predicate, T.symbol_rparen{}),
                            _ => +after_close =>
                              P.parse_ok{
                                A.cypher_node_pattern{
                                  variable,
                                  labels,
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

# --- Relationship ranges ------------------------------------------------------

def range_max_result(
  result: Maybe<&2, U32>,
  minimum: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match result:
    case Some{+maximum}:
      match minimum:
        case Some{+lower}:
          Bool.pick(
            P.CypherParse<A.CypherRange>,
            U32.is_gt(lower, maximum),
            P.parse_error{
              "relationship range minimum exceeds maximum",
              P.current_offset(state),
            },
            P.parse_ok{
              A.range_bounds{Some{lower}, Some{maximum}},
              P.advance_state(state),
            }
          )
        case None{}:
          P.parse_ok{
            A.range_bounds{minimum, Some{maximum}},
            P.advance_state(state),
          }
    case None{}:
      P.parse_error{"invalid relationship range", P.current_offset(state)}

def range_bounds_token(
  token: T.CypherToken,
  minimum: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match token:
    case T.cypher_token{T.token_integer{text}, _, _}:
      range_max_result(U32.read(text), minimum, state)
    case _:
      P.parse_ok{A.range_bounds{minimum, None{}}, state}

def range_bounds_after_dot_dot(
  minimum: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  range_bounds_token(P.peek_token(state), minimum, state)

def range_after_exact_token(
  token: T.CypherToken,
  value: U32,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
      +after_dot_dot = P.advance_state(state)
      range_bounds_after_dot_dot(Some{value}, after_dot_dot)
    case _:
      P.parse_ok{A.range_exact{value}, state}

def range_exact_after_result(
  result: Maybe<&2, U32>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match result:
    case Some{value}:
      +after_value = P.advance_state(state)
      range_after_exact_token(P.peek_token(after_value), value, after_value)
    case None{}:
      P.parse_error{"invalid relationship range", P.current_offset(state)}

def range_after_star_token(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match token:
    case T.cypher_token{T.token_integer{text}, _, _}:
      range_exact_after_result(U32.read(text), state)
    case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
      +after_dot_dot = P.advance_state(state)
      range_bounds_after_dot_dot(None{}, after_dot_dot)
    case _:
      P.parse_ok{A.range_bounds{None{}, None{}}, state}

def parse_relationship_range_token(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRange>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_star{}}, _, _}:
      +after_star = P.advance_state(state)
      range_after_star_token(P.peek_token(after_star), after_star)
    case _:
      P.parse_ok{A.range_none{}, state}

def parse_relationship_range(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherRange>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+_:
      parse_relationship_range_token(P.peek_token(state), state)

# --- Relationship patterns ----------------------------------------------------

def parse_relationship_parts(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<CypherRelationshipParts>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        Unit,
        CypherRelationshipParts,
        P.expect_symbol(state, T.symbol_lbracket{}),
        _ => +after_open =>
          P.parse_bind(
            Maybe<&2, String>,
            CypherRelationshipParts,
            parse_optional_identifier(P.peek_token(after_open), after_open),
            variable => +after_variable =>
              P.parse_bind(
                List<&2, String>,
                CypherRelationshipParts,
                parse_labels(after_variable, next_fuel),
                kinds => +after_kinds =>
                  P.parse_bind(
                    A.CypherRange,
                    CypherRelationshipParts,
                    parse_relationship_range(after_kinds, next_fuel),
                    range => +after_range =>
                      P.parse_bind(
                        Maybe<&2, A.CypherExpr>,
                        CypherRelationshipParts,
                        parse_pattern_properties(after_range, next_fuel),
                        properties => +after_properties =>
                          P.parse_bind(
                            Maybe<&2, A.CypherExpr>,
                            CypherRelationshipParts,
                            parse_pattern_predicate(after_properties, next_fuel),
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
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<CypherRelationshipParts>:
  match left_arrow:
    case True{}:
      parse_relationship_parts(P.advance_state(state), fuel)
    case False{}:
      P.parse_bind(
        Unit,
        CypherRelationshipParts,
        expect_relationship_dash(state),
        _ => +after_dash => parse_relationship_parts(after_dash, fuel)
      )

def parse_relationship_arrow(
  arrow: Bool,
  parts: CypherRelationshipParts,
  left_arrow: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRelationshipPattern>:
  match arrow parts:
    case True{} cypher_relationship_parts{variable, kinds, range, properties, predicate}:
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
        P.advance_state(state),
      }
    case False{} cypher_relationship_parts{variable, kinds, range, properties, predicate}:
      P.parse_bind(
        Unit,
        A.CypherRelationshipPattern,
        expect_relationship_dash(state),
        _ => +after_dash =>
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
            after_dash,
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
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherRelationshipPattern>:
  +left_arrow = P.token_has_symbol(P.peek_token(state), T.symbol_arrow_left{})
  P.parse_bind(
    CypherRelationshipParts,
    A.CypherRelationshipPattern,
    parse_relationship_leading(left_arrow, state, fuel),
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
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherRelationshipPattern>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, _, _}:
      parse_bare_relationship(A.direction_right{}, state)
    case T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, _, _}:
      Bool.pick(
        P.CypherParse<A.CypherRelationshipPattern>,
        arrow_has_bracket(token, peek_next_token(state)),
        parse_bracket_relationship_pattern(state, fuel),
        parse_bare_relationship(A.direction_left{}, state)
      )
    case T.cypher_token{T.token_symbol{T.symbol_dash_dash{}}, _, _}:
      Bool.pick(
        P.CypherParse<A.CypherRelationshipPattern>,
        arrow_has_bracket(token, peek_next_token(state)),
        parse_bracket_relationship_pattern(state, fuel),
        parse_bare_relationship(A.direction_none{}, state)
      )
    case _:
      parse_bracket_relationship_pattern(state, fuel)

def parse_relationship_pattern(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherRelationshipPattern>:
  parse_relationship_pattern_token(P.peek_token(state), state, fuel)

# --- Pattern chains and comma-separated parts --------------------------------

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
            parse_relationship_pattern(state, next_fuel),
            relationship => +after_relationship =>
              P.parse_bind(
                A.CypherNodePattern,
                A.CypherPatternChain,
                parse_node_pattern(after_relationship, next_fuel),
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

def parse_pattern_chain(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherPatternChain>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        A.CypherNodePattern,
        A.CypherPatternChain,
        parse_node_pattern(state, next_fuel),
        start => +next_state =>
          parse_chain_go(
            next_fuel,
            next_state,
            start,
            Nil{},
            relationship_start(P.peek_token(next_state))
          )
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

def parse_named_pattern_part(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherPatternPart>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        String,
        A.CypherPatternPart,
        P.parse_identifier(state),
        variable => +after_variable =>
          P.parse_bind(
            Unit,
            A.CypherPatternPart,
            P.expect_symbol(after_variable, T.symbol_eq{}),
            _ => +after_equal =>
              P.parse_bind(
                A.CypherPatternChain,
                A.CypherPatternPart,
                parse_pattern_chain(after_equal, next_fuel),
                chain => +next_state =>
                  P.parse_ok{A.pattern_part_named{variable, chain}, next_state}
              )
          )
      )

def parse_anonymous_pattern_part(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherPatternPart>:
  P.parse_map(
    A.CypherPatternChain,
    A.CypherPatternPart,
    parse_pattern_chain(state, fuel),
    chain => A.pattern_part_anonymous{chain}
  )

def parse_pattern_part_start(
  named: Bool,
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherPatternPart>:
  match named:
    case True{}:
      parse_named_pattern_part(state, fuel)
    case False{}:
      parse_anonymous_pattern_part(state, fuel)

def parse_pattern_part(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherPatternPart>:
  parse_pattern_part_start(
    named_pattern_start(P.peek_token(state), peek_next_token(state)),
    state,
    fuel
  )

def parse_pattern_parts_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherPatternPart>,
  expect_part: Bool,
  comma: Bool
) -> P.CypherParse<A.CypherPattern>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match expect_part:
        case True{}:
          P.parse_bind(
            A.CypherPatternPart,
            A.CypherPattern,
            parse_pattern_part(state, next_fuel),
            part => +next_state =>
              +next_comma = P.token_has_symbol(P.peek_token(next_state), T.symbol_comma{})
              parse_pattern_parts_go(
                next_fuel,
                next_state,
                part <> acc,
                False{},
                next_comma
              )
          )
        case False{}:
          match comma:
            case True{}:
              parse_pattern_parts_go(
                next_fuel,
                P.advance_state(state),
                acc,
                True{},
                False{}
              )
            case False{}:
              P.parse_ok{
                A.cypher_pattern{List.reverse(&2, A.CypherPatternPart, acc)},
                state,
              }

# --- Public pattern-expression entry point -----------------------------------

def parse_pattern_expr(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherPattern>:
  parse_pattern_parts_go(fuel, state, Nil{}, True{}, False{})

# --- EXISTS expressions -------------------------------------------------------

def token_is_exists(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_exists{}}, _, _}:
      True{}
    case _:
      False{}

def expect_exists_keyword_result(
  matches: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<Unit>:
  match matches:
    case True{}:
      P.parse_ok{Unit{}, P.advance_state(state)}
    case False{}:
      P.parse_error{"expected keyword", P.current_offset(state)}

def expect_exists_keyword(
  +state: P.CypherParseState
) -> P.CypherParse<Unit>:
  expect_exists_keyword_result(token_is_exists(P.peek_token(state)), state)

def parse_exists_parenthesized(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        Unit,
        A.CypherExpr,
        P.expect_symbol(state, T.symbol_lparen{}),
        _ => +after_open =>
          P.parse_bind(
            A.CypherPattern,
            A.CypherExpr,
            parse_pattern_expr(after_open, next_fuel),
            pattern => +after_pattern =>
              P.parse_bind(
                Unit,
                A.CypherExpr,
                P.expect_symbol(after_pattern, T.symbol_rparen{}),
                _ => +after_close =>
                  P.parse_ok{A.expr_exists{pattern}, after_close}
              )
          )
      )

def parse_exists_block(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        Unit,
        A.CypherExpr,
        P.expect_symbol(state, T.symbol_lbrace{}),
        _ => +after_open =>
          P.parse_bind(
            Unit,
            A.CypherExpr,
            P.expect_keyword(after_open, T.keyword_match{}),
            _ => +after_match =>
              P.parse_bind(
                A.CypherPattern,
                A.CypherExpr,
                parse_pattern_expr(after_match, next_fuel),
                pattern => +after_pattern =>
                  P.parse_bind(
                    Unit,
                    A.CypherExpr,
                    P.expect_symbol(after_pattern, T.symbol_rbrace{}),
                    _ => +after_close =>
                      P.parse_ok{A.expr_exists{pattern}, after_close}
                  )
              )
          )
      )

def parse_exists_body_token(
  token: T.CypherToken,
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
      parse_exists_parenthesized(state, fuel)
    case T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _}:
      parse_exists_block(state, fuel)
    case _:
      P.parse_error{"expected '(' or '{' after EXISTS", P.current_offset(state)}

def parse_exists_expr(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        Unit,
        A.CypherExpr,
        expect_exists_keyword(state),
        _ => +after_exists =>
          parse_exists_body_token(P.peek_token(after_exists), after_exists, next_fuel)
      )

# --- Pattern comprehensions ---------------------------------------------------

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

def pattern_comprehension_variable(pattern: A.CypherPattern) -> String:
  pattern_node_variable(pattern_start_node(pattern))

def parse_pattern_comprehension_pipe(
  +pattern: A.CypherPattern,
  where_expr: Maybe<&2, A.CypherExpr>,
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        Unit,
        A.CypherExpr,
        P.expect_symbol(state, T.symbol_pipe{}),
        _ => +after_pipe =>
          P.parse_bind(
            A.CypherExpr,
            A.CypherExpr,
            P.parse_expression(after_pipe, next_fuel),
            projection => +after_projection =>
              P.parse_bind(
                Unit,
                A.CypherExpr,
                P.expect_symbol(after_projection, T.symbol_rbracket{}),
                _ => +after_close =>
                  P.parse_ok{
                    A.expr_pattern_comprehension{
                      pattern_comprehension_variable(pattern),
                      pattern,
                      where_expr,
                      projection,
                    },
                    after_close,
                  }
              )
          )
      )

def parse_pattern_comprehension_is_where(
  pattern: A.CypherPattern,
  +state: P.CypherParseState,
  +fuel: Nat,
  has_where: Bool
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match has_where:
        case True{}:
          +after_where = P.advance_state(state)
          P.parse_bind(
            A.CypherExpr,
            A.CypherExpr,
            P.parse_expression(after_where, next_fuel),
            where_expr => +next_state =>
              parse_pattern_comprehension_pipe(
                pattern,
                Some{where_expr},
                next_state,
                next_fuel
              )
          )
        case False{}:
          parse_pattern_comprehension_pipe(pattern, None{}, state, next_fuel)

def parse_pattern_comprehension_where(
  pattern: A.CypherPattern,
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  parse_pattern_comprehension_is_where(
    pattern,
    state,
    fuel,
    P.token_has_keyword(P.peek_token(state), T.keyword_where{})
  )

def parse_pattern_comprehension_body(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  P.parse_bind(
    A.CypherPattern,
    A.CypherExpr,
    parse_pattern_expr(state, fuel),
    pattern => +after_pattern =>
      parse_pattern_comprehension_where(pattern, after_pattern, fuel)
  )

def parse_pattern_comprehension_expr(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"pattern fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        Unit,
        A.CypherExpr,
        P.expect_symbol(state, T.symbol_lbracket{}),
        _ => +after_open =>
          parse_pattern_comprehension_body(after_open, next_fuel)
      )

# --- Text drivers used by the conformance laws -------------------------------

def state_from_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<P.CypherParseState>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +initial : P.CypherParseState = P.cypher_parse_state{tokens, 0, fallback}
      P.parse_ok{initial, initial}

def parse_pattern_expr_end_token(
  token: T.CypherToken,
  pattern: A.CypherPattern,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPattern>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{pattern, state}
    case _:
      P.parse_error{"unexpected token after pattern expression", P.current_offset(state)}

def parse_exists_expr_end_token(
  token: T.CypherToken,
  expr: A.CypherExpr,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{expr, state}
    case _:
      P.parse_error{"unexpected token after EXISTS expression", P.current_offset(state)}

def parse_pattern_comprehension_end_token(
  token: T.CypherToken,
  expr: A.CypherExpr,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{expr, state}
    case _:
      P.parse_error{"unexpected token after pattern comprehension", P.current_offset(state)}

def parse_pattern_expr_text(+text: String) -> P.CypherParse<A.CypherPattern>:
  P.parse_bind(
    P.CypherParseState,
    A.CypherPattern,
    state_from_lex(L.lex(text), text),
    state => +next_state =>
      P.parse_bind(
        A.CypherPattern,
        A.CypherPattern,
        parse_pattern_expr(next_state, 1073741824n),
        pattern => +after_pattern =>
          parse_pattern_expr_end_token(P.peek_token(after_pattern), pattern, after_pattern)
      )
  )

def parse_exists_expr_text(+text: String) -> P.CypherParse<A.CypherExpr>:
  P.parse_bind(
    P.CypherParseState,
    A.CypherExpr,
    state_from_lex(L.lex(text), text),
    state => +next_state =>
      P.parse_bind(
        A.CypherExpr,
        A.CypherExpr,
        parse_exists_expr(next_state, 1073741824n),
        expr => +after_expr =>
          parse_exists_expr_end_token(P.peek_token(after_expr), expr, after_expr)
      )
  )

def parse_pattern_comprehension_expr_text(
  +text: String
) -> P.CypherParse<A.CypherExpr>:
  P.parse_bind(
    P.CypherParseState,
    A.CypherExpr,
    state_from_lex(L.lex(text), text),
    state => +next_state =>
      P.parse_bind(
        A.CypherExpr,
        A.CypherExpr,
        parse_pattern_comprehension_expr(next_state, 1073741824n),
        expr => +after_expr =>
          parse_pattern_comprehension_end_token(
            P.peek_token(after_expr),
            expr,
            after_expr
          )
      )
  )

# --- Small AST fixtures -------------------------------------------------------

def plain_node(variable: Maybe<&2, String>) -> A.CypherNodePattern:
  A.cypher_node_pattern{variable, Nil{}, None{}, None{}}

def plain_relationship(
  direction: A.CypherDirection,
  kinds: List<&2, String>
) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{
    direction,
    None{},
    kinds,
    A.range_none{},
    None{},
    None{},
  }

def plain_segment(
  relationship: A.CypherRelationshipPattern,
  node: A.CypherNodePattern
) -> A.CypherRelationshipSegment:
  A.cypher_relationship_segment{relationship, node}

def plain_chain(
  start: A.CypherNodePattern,
  segments: List<&2, A.CypherRelationshipSegment>
) -> A.CypherPatternChain:
  A.cypher_pattern_chain{start, segments}

def plain_pattern(parts: List<&2, A.CypherPatternPart>) -> A.CypherPattern:
  A.cypher_pattern{parts}

def one_segment_pattern(
  start: Maybe<&2, String>,
  relationship: A.CypherRelationshipPattern,
  end: Maybe<&2, String>
) -> A.CypherPattern:
  A.cypher_pattern{
    [
      A.pattern_part_anonymous{
        plain_chain(plain_node(start), [plain_segment(relationship, plain_node(end))])
      }
    ]
  }

# --- Pattern-expression laws -------------------------------------------------

law parses_single_node_variable:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)")) == Some{
    A.cypher_pattern{[A.pattern_part_anonymous{plain_chain(plain_node(Some{"a"}), Nil{})}]}
  } : Maybe<&2, A.CypherPattern>}

def parses_single_node_variable():
  {==}

law parses_anonymous_node:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("()")) == Some{
    A.cypher_pattern{[A.pattern_part_anonymous{plain_chain(plain_node(None{}), Nil{})}]}
  } : Maybe<&2, A.CypherPattern>}

def parses_anonymous_node():
  {==}

law parses_node_label_list:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a:Person:Actor)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(A.cypher_node_pattern{Some{"a"}, ["Person", "Actor"], None{}, None{}}, Nil{})
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_label_list():
  {==}

law parses_escaped_node_identifier:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(`a b`:Person)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(A.cypher_node_pattern{Some{"a b"}, ["Person"], None{}, None{}}, Nil{})
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_escaped_node_identifier():
  {==}

law parses_node_map_properties:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text(
    "(a:Person {name: 'Ada', age: 36})"
  )) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              ["Person"],
              Some{
                A.expr_map{
                  [
                    A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Ada"}}},
                    A.cypher_map_entry_expr{"age", A.expr_literal{A.cypher_integer{36}}},
                  ]
                }
              },
              None{},
            },
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_map_properties():
  {==}

law parses_empty_node_map:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a {})")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{Nil{}}}, None{}},
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_empty_node_map():
  {==}

law parses_node_where_predicate:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a WHERE a.age >= 18)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              Nil{},
              None{},
              Some{
                A.expr_binary{
                  A.binary_ge{},
                  A.expr_property{A.expr_variable{"a"}, "age"},
                  A.expr_literal{A.cypher_integer{18}},
                }
              },
            },
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_where_predicate():
  {==}

law parses_node_properties_and_where:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text(
    "(a {active: true} WHERE a.age > 20)"
  )) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              Nil{},
              Some{
                A.expr_map{
                  [A.cypher_map_entry_expr{"active", A.expr_literal{A.cypher_bool{True{}}}}]
                }
              },
              Some{
                A.expr_binary{
                  A.binary_gt{},
                  A.expr_property{A.expr_variable{"a"}, "age"},
                  A.expr_literal{A.cypher_integer{20}},
                }
              },
            },
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_properties_and_where():
  {==}

law parses_right_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R]->(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_right_relationship():
  {==}

law parses_left_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)<-[:R]-(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_left{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_left_relationship():
  {==}

law parses_undirected_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R]-(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_none{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_undirected_relationship():
  {==}

law parses_bidirectional_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)<-[:R]->(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_both{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bidirectional_relationship():
  {==}

law parses_relationship_variable_and_kinds:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[r:R:S]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        Some{"r"},
        ["R", "S"],
        A.range_none{},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_relationship_variable_and_kinds():
  {==}

law parses_unbounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{None{}, None{}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_unbounded_relationship_range():
  {==}

law parses_exact_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*2]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_exact{2},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_exact_relationship_range():
  {==}

law parses_bounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*1..3]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{Some{1}, Some{3}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_bounded_relationship_range():
  {==}

law parses_lower_bounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*2..]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{Some{2}, None{}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_lower_bounded_relationship_range():
  {==}

law parses_upper_bounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*..3]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{None{}, Some{3}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_upper_bounded_relationship_range():
  {==}

law parses_relationship_properties_and_predicate:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text(
    "(a)-[r:R*1..3 {since: 2020} WHERE r.active]-(b)"
  )) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_none{},
        Some{"r"},
        ["R"],
        A.range_bounds{Some{1}, Some{3}},
        Some{
          A.expr_map{
            [A.cypher_map_entry_expr{"since", A.expr_literal{A.cypher_integer{2020}}}]
          }
        },
        Some{A.expr_property{A.expr_variable{"r"}, "active"}},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_relationship_properties_and_predicate():
  {==}

law parses_multisegment_chain:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R]->(b)<-[:S]-(c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(
            plain_node(Some{"a"}),
            [
              plain_segment(plain_relationship(A.direction_right{}, ["R"]), plain_node(Some{"b"})),
              plain_segment(plain_relationship(A.direction_left{}, ["S"]), plain_node(Some{"c"})),
            ]
          )
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_multisegment_chain():
  {==}

law parses_bare_right_arrow:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-->(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, Nil{}), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bare_right_arrow():
  {==}

law parses_bare_left_arrow:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)<--(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_left{}, Nil{}), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bare_left_arrow():
  {==}

law parses_bare_undirected_arrow:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)--(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_none{}, Nil{}), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bare_undirected_arrow():
  {==}

law parses_short_bare_arrows:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)->(b)<-(c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(
            plain_node(Some{"a"}),
            [
              plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"})),
              plain_segment(plain_relationship(A.direction_left{}, Nil{}), plain_node(Some{"c"})),
            ]
          )
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_short_bare_arrows():
  {==}

law parses_named_pattern_part:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("p = (a)-->(b)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_named{
          "p",
          plain_chain(
            plain_node(Some{"a"}),
            [plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"}))]
          ),
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_named_pattern_part():
  {==}

law parses_comma_separated_patterns:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a), (b), (c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"a"}), Nil{})},
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"b"}), Nil{})},
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"c"}), Nil{})},
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_comma_separated_patterns():
  {==}

law parses_mixed_named_and_anonymous_patterns:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("p = (a)-->(b), (c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_named{
          "p",
          plain_chain(
            plain_node(Some{"a"}),
            [plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"}))]
          ),
        },
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"c"}), Nil{})},
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_mixed_named_and_anonymous_patterns():
  {==}

# --- Malformed pattern-expression laws ---------------------------------------

law rejects_empty_pattern:
  {parse_pattern_expr_text("") == P.parse_error{"expected symbol", 0} : P.CypherParse<A.CypherPattern>}

def rejects_empty_pattern():
  {==}

law rejects_unclosed_node:
  {parse_pattern_expr_text("(a") == P.parse_error{"expected symbol", 2} : P.CypherParse<A.CypherPattern>}

def rejects_unclosed_node():
  {==}

law rejects_dangling_label_colon:
  {parse_pattern_expr_text("(a:)") == P.parse_error{"expected identifier", 3} : P.CypherParse<A.CypherPattern>}

def rejects_dangling_label_colon():
  {==}

law rejects_dangling_second_label_colon:
  {parse_pattern_expr_text("(a:A:)") == P.parse_error{"expected identifier", 5} : P.CypherParse<A.CypherPattern>}

def rejects_dangling_second_label_colon():
  {==}

law rejects_map_without_colon:
  {parse_pattern_expr_text("(a {name 1})") == P.parse_error{"expected ':' after map key", 9} : P.CypherParse<A.CypherPattern>}

def rejects_map_without_colon():
  {==}

law rejects_map_without_value:
  {parse_pattern_expr_text("(a {name:})") == P.parse_error{"expected expression", 9} : P.CypherParse<A.CypherPattern>}

def rejects_map_without_value():
  {==}

law rejects_unclosed_map:
  {parse_pattern_expr_text("(a {name: 1)") == P.parse_error{"expected ',' or '}'", 11} : P.CypherParse<A.CypherPattern>}

def rejects_unclosed_map():
  {==}

law rejects_trailing_map_comma:
  {parse_pattern_expr_text("(a {name: 1,})") == P.parse_error{"expected identifier", 12} : P.CypherParse<A.CypherPattern>}

def rejects_trailing_map_comma():
  {==}

law rejects_missing_where_predicate:
  {parse_pattern_expr_text("(a WHERE)") == P.parse_error{"expected expression", 8} : P.CypherParse<A.CypherPattern>}

def rejects_missing_where_predicate():
  {==}

law rejects_unclosed_relationship:
  {parse_pattern_expr_text("(a)-[:R->(b)") == P.parse_error{"expected symbol", 7} : P.CypherParse<A.CypherPattern>}

def rejects_unclosed_relationship():
  {==}

law rejects_relationship_without_dash:
  {parse_pattern_expr_text("(a)[:R]->(b)") == P.parse_error{"unexpected token after pattern expression", 3} : P.CypherParse<A.CypherPattern>}

def rejects_relationship_without_dash():
  {==}

law rejects_single_dash_relationship:
  {parse_pattern_expr_text("(a)-(b)") == P.parse_error{"expected symbol", 4} : P.CypherParse<A.CypherPattern>}

def rejects_single_dash_relationship():
  {==}

law rejects_range_without_star:
  {parse_pattern_expr_text("(a)-[:R 2]->(b)") == P.parse_error{"expected symbol", 8} : P.CypherParse<A.CypherPattern>}

def rejects_range_without_star():
  {==}

law rejects_non_numeric_range:
  {parse_pattern_expr_text("(a)-[:R*x]->(b)") == P.parse_error{"expected symbol", 8} : P.CypherParse<A.CypherPattern>}

def rejects_non_numeric_range():
  {==}

law rejects_non_numeric_range_maximum:
  {parse_pattern_expr_text("(a)-[:R*1..x]->(b)") == P.parse_error{"expected symbol", 11} : P.CypherParse<A.CypherPattern>}

def rejects_non_numeric_range_maximum():
  {==}

law rejects_inverted_range:
  {parse_pattern_expr_text("(a)-[:R*3..1]->(b)") == P.parse_error{"relationship range minimum exceeds maximum", 11} : P.CypherParse<A.CypherPattern>}

def rejects_inverted_range():
  {==}

law rejects_dangling_pattern_comma:
  {parse_pattern_expr_text("(a),") == P.parse_error{"expected symbol", 4} : P.CypherParse<A.CypherPattern>}

def rejects_dangling_pattern_comma():
  {==}

law rejects_named_pattern_without_chain:
  {parse_pattern_expr_text("p =") == P.parse_error{"expected symbol", 3} : P.CypherParse<A.CypherPattern>}

def rejects_named_pattern_without_chain():
  {==}

law rejects_trailing_pattern_token:
  {parse_pattern_expr_text("(a) b") == P.parse_error{"unexpected token after pattern expression", 4} : P.CypherParse<A.CypherPattern>}

def rejects_trailing_pattern_token():
  {==}

law rejects_zero_pattern_fuel:
  {parse_pattern_expr(P.cypher_parse_state{Nil{}, 0, 0}, 0n) == P.parse_error{"pattern fuel exhausted", 0} : P.CypherParse<A.CypherPattern>}

def rejects_zero_pattern_fuel():
  {==}

# --- EXISTS laws --------------------------------------------------------------

law parses_parenthesized_exists:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS ((a)-[:R]->(b))")) == Some{
    A.expr_exists{
      one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"})
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_parenthesized_exists():
  {==}

law parses_exists_match_block:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS { MATCH (a)-[:R]->(b) }")) == Some{
    A.expr_exists{
      one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"})
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_exists_match_block():
  {==}

law parses_exists_named_pattern:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS { MATCH p = (a), (b) }")) == Some{
    A.expr_exists{
      A.cypher_pattern{
        [
          A.pattern_part_named{"p", plain_chain(plain_node(Some{"a"}), Nil{})},
          A.pattern_part_anonymous{plain_chain(plain_node(Some{"b"}), Nil{})},
        ]
      }
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_exists_named_pattern():
  {==}

law rejects_exists_without_keyword:
  {parse_exists_expr_text("MATCH (a)") == P.parse_error{"expected keyword", 0} : P.CypherParse<A.CypherExpr>}

def rejects_exists_without_keyword():
  {==}

law rejects_exists_without_body:
  {parse_exists_expr_text("EXISTS") == P.parse_error{"expected '(' or '{' after EXISTS", 6} : P.CypherParse<A.CypherExpr>}

def rejects_exists_without_body():
  {==}

law rejects_exists_without_pattern_wrapper:
  {parse_exists_expr_text("EXISTS (a)") == P.parse_error{"expected symbol", 8} : P.CypherParse<A.CypherExpr>}

def rejects_exists_without_pattern_wrapper():
  {==}

law rejects_unclosed_exists_wrapper:
  {parse_exists_expr_text("EXISTS ((a)") == P.parse_error{"expected symbol", 11} : P.CypherParse<A.CypherExpr>}

def rejects_unclosed_exists_wrapper():
  {==}

law rejects_exists_block_without_match:
  {parse_exists_expr_text("EXISTS { (a) }") == P.parse_error{"expected keyword", 9} : P.CypherParse<A.CypherExpr>}

def rejects_exists_block_without_match():
  {==}

law rejects_unclosed_exists_block:
  {parse_exists_expr_text("EXISTS { MATCH (a)") == P.parse_error{"expected symbol", 18} : P.CypherParse<A.CypherExpr>}

def rejects_unclosed_exists_block():
  {==}

law rejects_invalid_exists_body:
  {parse_exists_expr_text("EXISTS [(a)]") == P.parse_error{"expected '(' or '{' after EXISTS", 7} : P.CypherParse<A.CypherExpr>}

def rejects_invalid_exists_body():
  {==}

law rejects_trailing_exists_token:
  {parse_exists_expr_text("EXISTS ((a)) b") == P.parse_error{"unexpected token after EXISTS expression", 13} : P.CypherParse<A.CypherExpr>}

def rejects_trailing_exists_token():
  {==}

law rejects_zero_exists_fuel:
  {parse_exists_expr(P.cypher_parse_state{Nil{}, 0, 0}, 0n) == P.parse_error{"pattern fuel exhausted", 0} : P.CypherParse<A.CypherExpr>}

def rejects_zero_exists_fuel():
  {==}

# --- Pattern-comprehension laws ----------------------------------------------

law parses_pattern_comprehension_without_where:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(a)-[:R]->(b) | a]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"}),
      None{},
      A.expr_variable{"a"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_without_where():
  {==}

law parses_pattern_comprehension_with_where:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(a)-[:R]->(b) WHERE a.age > 30 | a.name]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"}),
      Some{
        A.expr_binary{
          A.binary_gt{},
          A.expr_property{A.expr_variable{"a"}, "age"},
          A.expr_literal{A.cypher_integer{30}},
        }
      },
      A.expr_property{A.expr_variable{"a"}, "name"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_with_where():
  {==}

law parses_pattern_comprehension_binary_projection:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(a) | a.age + 1]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      A.cypher_pattern{[A.pattern_part_anonymous{plain_chain(plain_node(Some{"a"}), Nil{})}]},
      None{},
      A.expr_binary{
        A.binary_add{},
        A.expr_property{A.expr_variable{"a"}, "age"},
        A.expr_literal{A.cypher_integer{1}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_binary_projection():
  {==}

law parses_pattern_comprehension_named_part:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[p = (a)-->(b) WHERE a = b | a]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      A.cypher_pattern{
        [
          A.pattern_part_named{
            "p",
            plain_chain(
              plain_node(Some{"a"}),
              [plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"}))]
            ),
          }
        ]
      },
      Some{
        A.expr_binary{
          A.binary_eq{},
          A.expr_variable{"a"},
          A.expr_variable{"b"},
        }
      },
      A.expr_variable{"a"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_named_part():
  {==}

law parses_anonymous_pattern_comprehension:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(:R) | 1]"
  )) == Some{
    A.expr_pattern_comprehension{
      "",
      A.cypher_pattern{
        [
          A.pattern_part_anonymous{
            plain_chain(A.cypher_node_pattern{None{}, ["R"], None{}, None{}}, Nil{})
          }
        ]
      },
      None{},
      A.expr_literal{A.cypher_integer{1}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_anonymous_pattern_comprehension():
  {==}

law rejects_pattern_comprehension_without_bracket:
  {parse_pattern_comprehension_expr_text("(a) | a") == P.parse_error{"expected symbol", 0} : P.CypherParse<A.CypherExpr>}

def rejects_pattern_comprehension_without_bracket():
  {==}

law rejects_empty_pattern_comprehension:
  {parse_pattern_comprehension_expr_text("[]") == P.parse_error{"expected symbol", 1} : P.CypherParse<A.CypherExpr>}

def rejects_empty_pattern_comprehension():
  {==}

law rejects_pattern_comprehension_without_pipe:
  {parse_pattern_comprehension_expr_text("[(a) a]") == P.parse_error{"expected symbol", 5} : P.CypherParse<A.CypherExpr>}

def rejects_pattern_comprehension_without_pipe():
  {==}

law rejects_pattern_comprehension_without_projection:
  {parse_pattern_comprehension_expr_text("[(a) |]") == P.parse_error{"expected expression", 6} : P.CypherParse<A.CypherExpr>}

def rejects_pattern_comprehension_without_projection():
  {==}

law rejects_pattern_comprehension_without_where_expr:
  {parse_pattern_comprehension_expr_text("[(a) WHERE | a]") == P.parse_error{"expected expression", 11} : P.CypherParse<A.CypherExpr>}

def rejects_pattern_comprehension_without_where_expr():
  {==}

law rejects_unclosed_pattern_comprehension:
  {parse_pattern_comprehension_expr_text("[(a) | a") == P.parse_error{"expected symbol", 8} : P.CypherParse<A.CypherExpr>}

def rejects_unclosed_pattern_comprehension():
  {==}

law rejects_pattern_comprehension_trailing_token:
  {parse_pattern_comprehension_expr_text("[(a) | a] b") == P.parse_error{"unexpected token after pattern comprehension", 10} : P.CypherParse<A.CypherExpr>}

def rejects_pattern_comprehension_trailing_token():
  {==}

law rejects_zero_pattern_comprehension_fuel:
  {parse_pattern_comprehension_expr(P.cypher_parse_state{Nil{}, 0, 0}, 0n) == P.parse_error{"pattern fuel exhausted", 0} : P.CypherParse<A.CypherExpr>}

def rejects_zero_pattern_comprehension_fuel():
  {==}
