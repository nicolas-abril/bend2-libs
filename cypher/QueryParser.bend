import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./ExtendedParser.bend as E
import ./ProcedureParser.bend as PR
import ./UpdateParser.bend as UP

# Reading-query parser.
#
# Supports:
#   - MATCH and OPTIONAL MATCH clauses
#   - UNWIND ... AS ...
#   - WITH projections
#   - RETURN projections
#   - DISTINCT, WHERE, ORDER BY, SKIP, LIMIT
#   - UNION and UNION ALL
#
# Updating clauses, procedures, and transaction scripts are separate layers.

def parsed_value(
  A: Data,
  result: P.CypherParse<A>
) -> Maybe<&2, A>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

def state_fuel(state: P.CypherParseState) -> Nat:
  # fuel only makes the parse provably terminate: a constant (counting tokens each time was quadratic)
  1073741824n

def expression_fuel(state: P.CypherParseState) -> Nat:
  # fuel only makes the parse provably terminate: a constant (counting tokens each time was quadratic)
  1073741824n

def update_fuel(state: P.CypherParseState) -> Nat:
  # fuel only makes the parse provably terminate: a constant (counting tokens each time was quadratic)
  1073741824n

# --- Return items ------------------------------------------------------------

def parse_alias(
  result: Maybe<&2, String>,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, String>>:
  match result:
    case Some{value}:
      P.parse_ok{Some{value}, P.advance_state(state)}
    case None{}:
      P.parse_error{"expected projection alias", P.current_offset(state)}

def parse_return_item_alias(
  as_keyword: Bool,
  expression: A.CypherExpr,
  +text: String,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReturnItem>:
  match as_keyword:
    case True{}:
      +after_as = P.advance_state(state)
      P.parse_bind(
        Maybe<&2, String>,
        A.CypherReturnItem,
        parse_alias(P.token_identifier(P.peek_token(after_as)), after_as),
        alias => +next_state =>
          P.parse_ok{A.cypher_return_item{expression, alias, text}, next_state}
      )
    case False{}:
      P.parse_ok{A.cypher_return_item{expression, None{}, text}, state}

def parse_return_item(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReturnItem>:
  P.parse_bind(
    A.CypherExpr,
    A.CypherReturnItem,
    E.parse_extended_expression(state, expression_fuel(state)),
    expression => +after_expression =>
      +as_keyword = P.token_has_keyword(P.peek_token(after_expression), T.keyword_as{})
      parse_return_item_alias(
        as_keyword,
        expression,
        P.consumed_text(state, after_expression),
        after_expression
      )
  )

def parse_return_items_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherReturnItem>,
  current: Maybe<&2, A.CypherReturnItem>,
  comma: Bool
) -> P.CypherParse<List<&2, A.CypherReturnItem>>:
  match fuel:
    case 0n:
      P.parse_error{"projection fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match current:
        case None{}:
          P.parse_bind(
            A.CypherReturnItem,
            List<&2, A.CypherReturnItem>,
            parse_return_item(state),
            +item => +next_state =>
              parse_return_items_go(
                next_fuel,
                next_state,
                item <> acc,
                Some{item},
                P.token_has_symbol(P.peek_token(next_state), T.symbol_comma{})
              )
          )
        case Some{_}:
          match comma:
            case True{}:
              +next_state = P.advance_state(state)
              parse_return_items_go(next_fuel, next_state, acc, None{}, False{})
            case False{}:
              P.parse_ok{List.reverse(&2, A.CypherReturnItem, acc), state}

def parse_star_return_item(
  star: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherReturnItem>>:
  match star:
    case True{}:
      +after_star = P.advance_state(state)
      # *, item, ...: more items may follow the star
      Bool.pick(
        P.CypherParse<List<&2, A.CypherReturnItem>>,
        P.token_has_symbol(P.peek_token(after_star), T.symbol_comma{}),
        parse_return_items_go(state_fuel(state), P.advance_state(after_star), [A.cypher_return_item{A.expr_star{}, None{}, ""}], None{}, False{}),
        P.parse_ok{[A.cypher_return_item{A.expr_star{}, None{}, ""}], after_star}
      )
    case False{}:
      parse_return_items_go(state_fuel(state), state, Nil{}, None{}, False{})

def parse_return_items(
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherReturnItem>>:
  parse_star_return_item(
    P.token_has_symbol(P.peek_token(state), T.symbol_star{}),
    state
  )

# --- Sort items --------------------------------------------------------------

def parse_sort_order(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherSortOrder>:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_asc{}}, _, _}:
      P.parse_ok{A.sort_ascending{}, P.advance_state(state)}
    case T.cypher_token{T.token_keyword{T.keyword_ascending{}}, _, _}:
      P.parse_ok{A.sort_ascending{}, P.advance_state(state)}
    case T.cypher_token{T.token_keyword{T.keyword_desc{}}, _, _}:
      P.parse_ok{A.sort_descending{}, P.advance_state(state)}
    case T.cypher_token{T.token_keyword{T.keyword_descending{}}, _, _}:
      P.parse_ok{A.sort_descending{}, P.advance_state(state)}
    case _:
      P.parse_ok{A.sort_ascending{}, state}

def parse_sort_item(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherSortItem>:
  P.parse_bind(
    A.CypherExpr,
    A.CypherSortItem,
    E.parse_extended_expression(state, expression_fuel(state)),
    expression => +after_expression =>
      P.parse_bind(
        A.CypherSortOrder,
        A.CypherSortItem,
        parse_sort_order(P.peek_token(after_expression), after_expression),
        order => +next_state =>
          P.parse_ok{A.cypher_sort_item{expression, order}, next_state}
      )
  )

def parse_sort_items_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherSortItem>,
  current: Maybe<&2, A.CypherSortItem>,
  comma: Bool
) -> P.CypherParse<List<&2, A.CypherSortItem>>:
  match fuel:
    case 0n:
      P.parse_error{"ordering fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match current:
        case None{}:
          P.parse_bind(
            A.CypherSortItem,
            List<&2, A.CypherSortItem>,
            parse_sort_item(state),
            +item => +next_state =>
              parse_sort_items_go(
                next_fuel,
                next_state,
                item <> acc,
                Some{item},
                P.token_has_symbol(P.peek_token(next_state), T.symbol_comma{})
              )
          )
        case Some{_}:
          match comma:
            case True{}:
              +next_state = P.advance_state(state)
              parse_sort_items_go(next_fuel, next_state, acc, None{}, False{})
            case False{}:
              P.parse_ok{List.reverse(&2, A.CypherSortItem, acc), state}

def parse_sort_items(
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherSortItem>>:
  parse_sort_items_go(state_fuel(state), state, Nil{}, None{}, False{})

# --- Projection --------------------------------------------------------------

def parse_projection_is_where(
  where_keyword: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match where_keyword:
    case True{}:
      P.parse_bind(
        A.CypherExpr,
        Maybe<&2, A.CypherExpr>,
        E.parse_extended_expression(
          P.advance_state(state),
          expression_fuel(P.advance_state(state))
        ),
        expression => +next_state => P.parse_ok{Some{expression}, next_state}
      )
    case False{}:
      P.parse_ok{None{}, state}

def parse_projection_where(
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  +where_keyword = P.token_has_keyword(P.peek_token(state), T.keyword_where{})
  parse_projection_is_where(where_keyword, state)

def parse_projection_is_order(
  order_keyword: Bool,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherSortItem>>:
  match order_keyword:
    case True{}:
      P.parse_bind(
        Unit,
        List<&2, A.CypherSortItem>,
        P.expect_keyword(P.advance_state(state), T.keyword_by{}),
        _ => +after_by => parse_sort_items(after_by)
      )
    case False{}:
      P.parse_ok{Nil{}, state}

def parse_projection_order(
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherSortItem>>:
  +order_keyword = P.token_has_keyword(P.peek_token(state), T.keyword_order{})
  parse_projection_is_order(order_keyword, state)

def parse_projection_is_pagination(
  matches: Bool,
  keyword: T.CypherKeyword,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match matches:
    case True{}:
      P.parse_bind(
        A.CypherExpr,
        Maybe<&2, A.CypherExpr>,
        E.parse_extended_expression(
          P.advance_state(state),
          expression_fuel(P.advance_state(state))
        ),
        expression => +next_state => P.parse_ok{Some{expression}, next_state}
      )
    case False{}:
      P.parse_ok{None{}, state}

def parse_projection_pagination(
  +keyword: T.CypherKeyword,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  +matches = P.token_has_keyword(P.peek_token(state), keyword)
  parse_projection_is_pagination(matches, keyword, state)

def parse_projection(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherProjection>:
  +distinct = P.token_has_keyword(P.peek_token(state), T.keyword_distinct{})
  +after_distinct = Bool.pick(
    P.CypherParseState,
    distinct,
    P.advance_state(state),
    state
  )
  P.parse_bind(
    List<&2, A.CypherReturnItem>,
    A.CypherProjection,
    parse_return_items(after_distinct),
    items => +after_items =>
      P.parse_bind(
        Maybe<&2, A.CypherExpr>,
        A.CypherProjection,
        parse_projection_where(after_items),
        where_expr => +after_where =>
          P.parse_bind(
            List<&2, A.CypherSortItem>,
            A.CypherProjection,
            parse_projection_order(after_where),
            order => +after_order =>
              P.parse_bind(
                Maybe<&2, A.CypherExpr>,
                A.CypherProjection,
                parse_projection_pagination(T.keyword_skip{}, after_order),
                skip => +after_skip =>
                  P.parse_bind(
                    Maybe<&2, A.CypherExpr>,
                    A.CypherProjection,
                    parse_projection_pagination(T.keyword_limit{}, after_skip),
                    limit => +after_limit =>
                      P.parse_ok{
                        A.cypher_projection{
                          distinct,
                          items,
                          where_expr,
                          order,
                          skip,
                          limit,
                        },
                        after_limit,
                      }
                  )
              )
          )
      )
  )

# --- Reading clauses ---------------------------------------------------------

def parse_unwind_clause(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  P.parse_bind(
    Unit,
    A.CypherReadingClause,
    P.expect_keyword(state, T.keyword_unwind{}),
    _ => +after_unwind =>
      P.parse_bind(
        A.CypherExpr,
        A.CypherReadingClause,
        E.parse_extended_expression(after_unwind, expression_fuel(after_unwind)),
        expression => +after_expression =>
          P.parse_bind(
            Unit,
            A.CypherReadingClause,
            P.expect_keyword(after_expression, T.keyword_as{}),
            _ => +after_as =>
              P.parse_bind(
                String,
                A.CypherReadingClause,
                P.parse_identifier(after_as),
                variable => +after_variable =>
                  P.parse_ok{
                    A.clause_unwind{expression, variable},
                    after_variable,
                  }
              )
          )
      )
  )

def parse_with_clause(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  P.parse_bind(
    Unit,
    A.CypherReadingClause,
    P.expect_keyword(state, T.keyword_with{}),
    _ => +after_with =>
      P.parse_bind(
        A.CypherProjection,
        A.CypherReadingClause,
        parse_projection(after_with),
        projection => +next_state =>
          P.parse_ok{A.clause_with{projection}, next_state}
      )
  )

type CypherReadingStart is Data:
  reading_match{}
  reading_unwind{}
  reading_with{}
  reading_call{}
  reading_stop{}

# --- CALL { subquery } -----------------------------------------------------------
# The tokens between the braces are kept; QueryEval parses and runs them per row.

def call_brace_start(state: P.CypherParseState) -> Bool:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      match tokens:
        case T.cypher_token{T.token_keyword{T.keyword_call{}}, _, _} <> T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _} <> _:
          True{}
        case _:
          False{}

def parse_call_subquery.result(
  captured: Maybe<&2, E.CypherBraced>,
  +after_open: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  match captured:
    case None{}:
      P.parse_error{"expected '}'", P.current_offset(after_open)}
    case Some{E.cypher_braced{inner, consumed}}:
      P.parse_ok{A.clause_subquery{inner}, E.advance_n(consumed, after_open)}

def parse_call_subquery.go(+after_open: P.CypherParseState) -> P.CypherParse<A.CypherReadingClause>:
  match after_open:
    case P.cypher_parse_state{tokens, _, _}:
      parse_call_subquery.result(E.capture_braced(tokens, 1n, Nil{}, 0n), after_open)

# state is at CALL, followed by '{'
def parse_call_subquery(+state: P.CypherParseState) -> P.CypherParse<A.CypherReadingClause>:
  parse_call_subquery.go(P.advance_state(P.advance_state(state)))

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
        E.parse_extended_expression(after_where, 1073741824n),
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
        E.parse_pattern(after_match),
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

def parse_reading_start(
  kind: CypherReadingStart,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  match kind:
    case reading_match{}:
      parse_match_clause(state)
    case reading_unwind{}:
      parse_unwind_clause(state)
    case reading_with{}:
      parse_with_clause(state)
    case reading_call{}:
      Bool.pick(P.CypherParse<A.CypherReadingClause>, call_brace_start(state), parse_call_subquery(state), PR.parse_call_clause(state))
    case reading_stop{}:
      P.parse_error{"expected reading clause", P.current_offset(state)}

# --- Unified query-clause loop ------------------------------------------------

type CypherClauseStart is Data:
  clause_start_reading{kind: CypherReadingStart}
  clause_start_updating{}
  clause_start_stop{}

def is_updating_start_token(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_create{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_merge{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_remove{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_delete{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_detach{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_foreach{}}, _, _}:
      True{}
    case _:
      False{}

def classify_reading_start_result(+token: T.CypherToken) -> CypherClauseStart:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_match{}}, _, _}:
      clause_start_reading{reading_match{}}
    case T.cypher_token{T.token_keyword{T.keyword_optional{}}, _, _}:
      clause_start_reading{reading_match{}}
    case T.cypher_token{T.token_keyword{T.keyword_unwind{}}, _, _}:
      clause_start_reading{reading_unwind{}}
    case T.cypher_token{T.token_keyword{T.keyword_with{}}, _, _}:
      clause_start_reading{reading_with{}}
    case T.cypher_token{T.token_keyword{T.keyword_call{}}, _, _}:
      clause_start_reading{reading_call{}}
    case _:
      clause_start_stop{}

def classify_clause_start(+token: T.CypherToken) -> CypherClauseStart:
  Bool.pick(
    CypherClauseStart,
    is_updating_start_token(token),
    clause_start_updating{},
    Bool.pick(
      CypherClauseStart,
      P.token_is_word(token, "mandatory"),
      clause_start_reading{reading_match{}},
      classify_reading_start_result(token)
    )
  )

def reading_kind_allowed_after_update(kind: CypherReadingStart) -> Bool:
  match kind:
    case reading_with{}:
      True{}
    case _:
      False{}

def parse_query_clauses_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherQueryClause>,
  after_update: Bool,
  start: CypherClauseStart
) -> P.CypherParse<List<&2, A.CypherQueryClause>>:
  match fuel:
    case 0n:
      P.parse_error{"query fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match start:
        case clause_start_stop{}:
          P.parse_ok{List.reverse(&2, A.CypherQueryClause, acc), state}
        case clause_start_updating{}:
          P.parse_bind(
            A.CypherUpdatingClause,
            List<&2, A.CypherQueryClause>,
            UP.parse_update_clause(state, update_fuel(state)),
            clause => +next_state =>
              parse_query_clauses_go(
                next_fuel,
                next_state,
                A.clause_updating{clause} <> acc,
                True{},
                classify_clause_start(P.peek_token(next_state))
              )
          )
        case clause_start_reading{+kind}:
          Bool.pick(
            P.CypherParse<List<&2, A.CypherQueryClause>>,
            Bool.and(after_update, Bool.not(reading_kind_allowed_after_update(kind))),
            P.parse_error{"reading clause after update requires WITH", P.current_offset(state)},
            P.parse_bind(
              A.CypherReadingClause,
              List<&2, A.CypherQueryClause>,
              parse_reading_start(kind, state),
              clause => +next_state =>
                parse_query_clauses_go(
                  next_fuel,
                  next_state,
                  A.clause_reading{clause} <> acc,
                  False{},
                  classify_clause_start(P.peek_token(next_state))
                )
            )
          )

def parse_query_clauses(
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherQueryClause>>:
  parse_query_clauses_go(
    state_fuel(state),
    state,
    Nil{},
    False{},
    classify_clause_start(P.peek_token(state))
  )

# --- Single queries and unions ----------------------------------------------

def parse_query_return(
  clauses: List<&2, A.CypherQueryClause>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  P.parse_bind(
    Unit,
    A.CypherQuery,
    P.expect_keyword(state, T.keyword_return{}),
    _ => +after_return =>
      P.parse_bind(
        A.CypherProjection,
        A.CypherQuery,
        parse_projection(after_return),
        projection => +next_state =>
          P.parse_ok{
            A.query_single{clauses, Some{projection}},
            next_state,
          }
      )
  )

def parse_query_optional_return(
  has_return: Bool,
  +clauses: List<&2, A.CypherQueryClause>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  match has_return:
    case True{}:
      parse_query_return(clauses, state)
    case False{}:
      P.parse_ok{A.query_single{clauses, None{}}, state}

def clause_is_call(clause: A.CypherQueryClause) -> Bool:
  match clause:
    case A.clause_reading{A.clause_call{_}}:
      True{}
    case A.clause_reading{A.clause_subquery{_}}:
      True{}
    case _:
      False{}

def clauses_end_with_call_go(clauses: List<&2, A.CypherQueryClause>) -> Bool:
  match clauses:
    case Nil{}:
      False{}
    case clause <> rest:
      match rest:
        case Nil{}:
          clause_is_call(clause)
        case _:
          clauses_end_with_call_go(rest)

def clauses_have_updating(clauses: List<&2, A.CypherQueryClause>) -> Bool:
  match clauses:
    case Nil{}:
      False{}
    case A.clause_updating{_} <> _:
      True{}
    case _ <> rest:
      clauses_have_updating(rest)

def parse_query_reading_finish(
  may_finish: Bool,
  +clauses: List<&2, A.CypherQueryClause>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  match may_finish:
    case True{}:
      parse_query_optional_return(
        P.token_has_keyword(P.peek_token(state), T.keyword_return{}),
        clauses,
        state
      )
    case False{}:
      parse_query_return(clauses, state)

def parse_query_after_clauses(
  +clauses: List<&2, A.CypherQueryClause>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  Bool.pick(
    P.CypherParse<A.CypherQuery>,
    clauses_have_updating(clauses),
    parse_query_optional_return(
      P.token_has_keyword(P.peek_token(state), T.keyword_return{}),
      clauses,
      state
    ),
    parse_query_reading_finish(clauses_end_with_call_go(clauses), clauses, state)
  )

def skip_query_prefix_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  token: T.CypherToken
) -> P.CypherParseState:
  match fuel:
    case 0n:
      state
    case 1n+next_fuel:
      match token:
        case T.cypher_token{T.token_keyword{T.keyword_cypher{}}, _, _}:
          +next_state = P.advance_state(state)
          skip_query_prefix_go(next_fuel, next_state, P.peek_token(next_state))
        case T.cypher_token{T.token_keyword{T.keyword_explain{}}, _, _}:
          +next_state = P.advance_state(state)
          skip_query_prefix_go(next_fuel, next_state, P.peek_token(next_state))
        case T.cypher_token{T.token_keyword{T.keyword_profile{}}, _, _}:
          +next_state = P.advance_state(state)
          skip_query_prefix_go(next_fuel, next_state, P.peek_token(next_state))
        case _:
          state

def skip_query_prefixes(
  +state: P.CypherParseState
) -> P.CypherParseState:
  skip_query_prefix_go(state_fuel(state), state, P.peek_token(state))

def parse_single_query(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  +after_prefix = skip_query_prefixes(state)
  P.parse_bind(
    List<&2, A.CypherQueryClause>,
    A.CypherQuery,
    parse_query_clauses(after_prefix),
    clauses => +after_clauses => parse_query_after_clauses(clauses, after_clauses)
  )

def union_mode_conflicts(
  all: Bool,
  all_keyword: Bool,
  branches: List<&2, A.CypherQuery>
) -> Bool:
  match branches:
    case _ <> _ <> _:
      Bool.xor(all, all_keyword)
    case _:
      False{}

def parse_union_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +all: Bool,
  +branches: List<&2, A.CypherQuery>,
  union_keyword: Bool
) -> P.CypherParse<A.CypherQuery>:
  match fuel:
    case 0n:
      P.parse_error{"union fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match union_keyword:
        case False{}:
          P.parse_ok{
            A.query_union{List.reverse(&2, A.CypherQuery, branches), all},
            state,
          }
        case True{}:
          +after_union = P.advance_state(state)
          +all_keyword = P.token_has_keyword(P.peek_token(after_union), T.keyword_all{})
          +after_all = Bool.pick(
            P.CypherParseState,
            all_keyword,
            P.advance_state(after_union),
            after_union
          )
          Bool.pick(
            P.CypherParse<A.CypherQuery>,
            union_mode_conflicts(all, all_keyword, branches),
            P.parse_error{"cannot mix UNION and UNION ALL", P.current_offset(after_union)},
            P.parse_bind(
              A.CypherQuery,
              A.CypherQuery,
              parse_single_query(after_all),
              branch => +next_state =>
                parse_union_go(
                  next_fuel,
                  next_state,
                  Bool.or(all, all_keyword),
                  branch <> branches,
                  P.token_has_keyword(P.peek_token(next_state), T.keyword_union{})
                )
            )
          )

def parse_query_after_first(
  union_keyword: Bool,
  first: A.CypherQuery,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  match union_keyword:
    case False{}:
      P.parse_ok{first, state}
    case True{}:
      parse_union_go(
        state_fuel(state),
        state,
        False{},
        [first],
        True{}
      )

def parse_query(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  P.parse_bind(
    A.CypherQuery,
    A.CypherQuery,
    parse_single_query(state),
    first => +next_state =>
      parse_query_after_first(
        P.token_has_keyword(P.peek_token(next_state), T.keyword_union{}),
        first,
        next_state
      )
  )

def parse_query_end_token(
  token: T.CypherToken,
  query: A.CypherQuery,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{query, state}
    case _:
      P.parse_error{"unexpected token after query", P.current_offset(state)}

def parse_query_end(
  query: A.CypherQuery,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherQuery>:
  parse_query_end_token(P.peek_token(state), query, state)

def parse_query_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<A.CypherQuery>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +state : P.CypherParseState = P.cypher_parse_state{tokens, 0, fallback}
      P.parse_bind(
        A.CypherQuery,
        A.CypherQuery,
        parse_query(state),
        query => +next_state => parse_query_end(query, next_state)
      )

def parse_query_text(+text: String) -> P.CypherParse<A.CypherQuery>:
  parse_query_lex(L.lex(text), text)

# --- Laws --------------------------------------------------------------------

law parses_match_return:
  {parsed_value(A.CypherQuery, parse_query_text(
    "MATCH (a:Person)-[:KNOWS]->(b:Person) RETURN a, b"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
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
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [
            A.cypher_return_item{A.expr_variable{"a"}, None{}, "a"},
            A.cypher_return_item{A.expr_variable{"b"}, None{}, "b"},
          ],
          None{},
          Nil{},
          None{},
          None{},
        },
      },
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_match_return():
  {==}

law parses_star_projection:
  {parsed_value(A.CypherQuery, parse_query_text(
    "RETURN *"
  )) == Some{
    A.query_single{
      Nil{},
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_star{}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        },
      },
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_star_projection():
  {==}

law parses_unwind_with_return:
  {parsed_value(A.CypherQuery, parse_query_text(
    "UNWIND [1, 2] AS n WITH n WHERE n > 1 RETURN n AS value"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{
              [
                A.expr_literal{A.cypher_integer{1}},
                A.expr_literal{A.cypher_integer{2}},
              ]
            },
            "n",
          }
        },
        A.clause_reading{
          A.clause_with{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"n"}, None{}, "n"}],
              Some{
                A.expr_binary{
                  A.binary_gt{},
                  A.expr_variable{"n"},
                  A.expr_literal{A.cypher_integer{1}},
                }
              },
              Nil{},
              None{},
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"n"}, Some{"value"}, "n"}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_unwind_with_return():
  {==}

law parses_union_all:
  {parsed_value(A.CypherQuery, parse_query_text(
    "MATCH (a) RETURN a UNION ALL MATCH (b) RETURN b"
  )) == Some{
    A.query_union{
      [
        A.query_single{
          [
            A.clause_reading{
              A.clause_match{
                False{},
                A.cypher_pattern{
                  [A.pattern_part_anonymous{
                    A.cypher_pattern_chain{
                      A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
                      Nil{},
                    },
                  }],
                },
                None{},
              }
            },
          ],
          Some{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"a"}, None{}, "a"}],
              None{},
              Nil{},
              None{},
              None{},
            },
          },
        },
        A.query_single{
          [
            A.clause_reading{
              A.clause_match{
                False{},
                A.cypher_pattern{
                  [A.pattern_part_anonymous{
                    A.cypher_pattern_chain{
                      A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
                      Nil{},
                    },
                  }],
                },
                None{},
              }
            },
          ],
          Some{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"b"}, None{}, "b"}],
              None{},
              Nil{},
              None{},
              None{},
            },
          },
        },
      ],
      True{},
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_union_all():
  {==}

law parses_call_query:
  {parsed_value(A.CypherQuery, parse_query_text(
    "CALL db.labels() YIELD label AS name RETURN name"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_call{
            A.cypher_procedure_call{
              Some{"db"},
              "labels",
              Nil{},
              [A.cypher_yield_item{"label", Some{"name"}}],
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"name"}, None{}, "name"}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_call_query():
  {==}

law parses_match_set_return:
  {parsed_value(A.CypherQuery, parse_query_text(
    "MATCH (a:Person) SET a.age = 31 RETURN a.age"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_match{
            False{},
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
                  Nil{},
                }
              }]
            },
            None{},
          }
        },
        A.clause_updating{
          A.clause_set{
            [
              A.set_property{
                A.expr_property{A.expr_variable{"a"}, "age"},
                A.expr_literal{A.cypher_integer{31}},
              }
            ]
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_property{A.expr_variable{"a"}, "age"}, None{}, "a.age"}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_match_set_return():
  {==}

law parses_updating_only_query:
  {parsed_value(A.CypherQuery, parse_query_text(
    "CREATE (a:Person {name: 'Ada'})"
  )) == Some{
    A.query_single{
      [
        A.clause_updating{
          A.clause_create{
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
                    None{},
                  },
                  Nil{},
                }
              }]
            }
          }
        },
      ],
      None{},
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_updating_only_query():
  {==}

law rejects_empty_return:
  {parsed_value(A.CypherQuery, parse_query_text("RETURN")) == None{} : Maybe<&2, A.CypherQuery>}

def rejects_empty_return():
  {==}

law parses_call_without_return:
  {parsed_value(A.CypherQuery, parse_query_text("CALL foo()")) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_call{
            A.cypher_procedure_call{None{}, "foo", Nil{}, Nil{}, None{}}
          }
        },
      ],
      None{},
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_call_without_return():
  {==}

law parses_interleaved_update_with:
  {parsed_value(A.CypherQuery, parse_query_text(
    "UNWIND [1] AS x CREATE () WITH x RETURN x"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{[A.expr_literal{A.cypher_integer{1}}]},
            "x",
          }
        },
        A.clause_updating{
          A.clause_create{
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{None{}, Nil{}, None{}, None{}},
                  Nil{},
                }
              }]
            }
          }
        },
        A.clause_reading{
          A.clause_with{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"x"}, None{}, "x"}],
              None{},
              Nil{},
              None{},
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"x"}, None{}, "x"}],
          None{},
          Nil{},
          None{},
          None{},
        },
      },
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_interleaved_update_with():
  {==}

law rejects_reading_after_update_without_with:
  {parsed_value(A.CypherQuery, parse_query_text("CREATE (a) MATCH (b) RETURN a")) == None{} : Maybe<&2, A.CypherQuery>}

def rejects_reading_after_update_without_with():
  {==}

law parses_non_reserved_keyword_label:
  {parsed_value(A.CypherQuery, parse_query_text("CREATE (:Begin)")) == Some{
    A.query_single{
      [
        A.clause_updating{
          A.clause_create{
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{None{}, ["Begin"], None{}, None{}},
                  Nil{},
                }
              }]
            }
          }
        },
      ],
      None{},
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_non_reserved_keyword_label():
  {==}

# A label is a schema name, which may be a reserved word (openCypher 9's
# SchemaName; the TCK uses [:CONTAINS], [:IN] and {null: ...}).
law accepts_reserved_keyword_label:
  {Maybe.is_some(&2, A.CypherQuery, parsed_value(A.CypherQuery, parse_query_text("CREATE (:Match)"))) == True{} : Bool}

def accepts_reserved_keyword_label():
  {==}

law rejects_mixed_union_modes:
  {parsed_value(A.CypherQuery, parse_query_text(
    "RETURN 1 UNION RETURN 2 UNION ALL RETURN 3"
  )) == None{} : Maybe<&2, A.CypherQuery>}

def rejects_mixed_union_modes():
  {==}

# --- MATCH laws ----------------------------------------------------------------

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
