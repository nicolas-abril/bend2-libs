import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./QueryParser.bend as Q

# openCypher script parser.
#
# Parses query statements and BEGIN / COMMIT / ROLLBACK transaction statements.
# Semicolons separate statements; leading, trailing, and repeated semicolons are
# accepted. Transaction statements accept the optional TRANSACTION suffix.

def state_fuel(state: P.CypherParseState) -> Nat:
  # fuel only makes the parse provably terminate: a constant (counting tokens each time was quadratic)
  1073741824n

def skip_transaction_suffix(
  +state: P.CypherParseState
) -> P.CypherParseState:
  Bool.pick(
    P.CypherParseState,
    P.token_has_keyword(P.peek_token(state), T.keyword_transaction{}),
    P.advance_state(state),
    state
  )

def parse_begin_statement(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherStatement>:
  P.parse_bind(
    Unit,
    A.CypherStatement,
    P.expect_keyword(state, T.keyword_begin{}),
    _ => +after_begin =>
      P.parse_ok{A.statement_begin{}, skip_transaction_suffix(after_begin)}
  )

def parse_commit_statement(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherStatement>:
  P.parse_bind(
    Unit,
    A.CypherStatement,
    P.expect_keyword(state, T.keyword_commit{}),
    _ => +after_commit =>
      P.parse_ok{A.statement_commit{}, skip_transaction_suffix(after_commit)}
  )

def parse_rollback_statement(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherStatement>:
  P.parse_bind(
    Unit,
    A.CypherStatement,
    P.expect_keyword(state, T.keyword_rollback{}),
    _ => +after_rollback =>
      P.parse_ok{A.statement_rollback{}, skip_transaction_suffix(after_rollback)}
  )

type CypherStatementStart is Data:
  statement_start_query{}
  statement_start_begin{}
  statement_start_commit{}
  statement_start_rollback{}

def classify_statement_start(token: T.CypherToken) -> CypherStatementStart:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_begin{}}, _, _}:
      statement_start_begin{}
    case T.cypher_token{T.token_keyword{T.keyword_commit{}}, _, _}:
      statement_start_commit{}
    case T.cypher_token{T.token_keyword{T.keyword_rollback{}}, _, _}:
      statement_start_rollback{}
    case T.cypher_token{T.token_eof{}, _, _}:
      statement_start_query{}
    case _:
      statement_start_query{}

def parse_statement_start(
  kind: CypherStatementStart,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherStatement>:
  match kind:
    case statement_start_begin{}:
      parse_begin_statement(state)
    case statement_start_commit{}:
      parse_commit_statement(state)
    case statement_start_rollback{}:
      parse_rollback_statement(state)
    case statement_start_query{}:
      P.parse_map(
        A.CypherQuery,
        A.CypherStatement,
        Q.parse_query(state),
        query => A.statement_query{query}
      )

def parse_script_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherStatement>,
  token: T.CypherToken
) -> P.CypherParse<A.CypherScript>:
  match fuel:
    case 0n:
      P.parse_error{"script fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match token:
        case T.cypher_token{T.token_eof{}, _, _}:
          P.parse_ok{A.cypher_script{List.reverse(&2, A.CypherStatement, acc)}, state}
        case T.cypher_token{T.token_symbol{T.symbol_semicolon{}}, _, _}:
          +next_state = P.advance_state(state)
          parse_script_go(next_fuel, next_state, acc, P.peek_token(next_state))
        case _:
          +kind = classify_statement_start(token)
          P.parse_bind(
            A.CypherStatement,
            A.CypherScript,
            parse_statement_start(kind, state),
            statement => +next_state =>
              parse_script_go(next_fuel, next_state, statement <> acc, P.peek_token(next_state))
          )

def parse_script_end_token(
  token: T.CypherToken,
  script: A.CypherScript,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherScript>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{script, state}
    case _:
      P.parse_error{"unexpected token after script", P.current_offset(state)}

def parse_script_end(
  script: A.CypherScript,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherScript>:
  parse_script_end_token(P.peek_token(state), script, state)

def parse_script_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<A.CypherScript>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +state : P.CypherParseState = P.cypher_parse_state{tokens, 0, fallback}
      P.parse_bind(
        A.CypherScript,
        A.CypherScript,
        parse_script_go(state_fuel(state), state, Nil{}, P.peek_token(state)),
        script => +next_state => parse_script_end(script, next_state)
      )

def parse_script_text(+text: String) -> P.CypherParse<A.CypherScript>:
  parse_script_lex(L.lex(text), text)

def parsed_script_value(
  result: P.CypherParse<A.CypherScript>
) -> Maybe<&2, A.CypherScript>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

# --- Laws --------------------------------------------------------------------

law parses_transaction_script:
  {parsed_script_value(parse_script_text(
    "BEGIN TRANSACTION; MATCH (a) RETURN a; COMMIT TRANSACTION;"
  )) == Some{
    A.cypher_script{
      [
        A.statement_begin{},
        A.statement_query{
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
                      }
                    }]
                  },
                  None{},
                }
              }
            ],
            Some{
              A.cypher_projection{
                False{},
                [A.cypher_return_item{A.expr_variable{"a"}, None{}, "a"}],
                None{},
                Nil{},
                None{},
                None{},
              }
            },
          }
        },
        A.statement_commit{},
      ]
    }
  } : Maybe<&2, A.CypherScript>}

def parses_transaction_script():
  {==}

law parses_rollback_script:
  {parsed_script_value(parse_script_text(
    "BEGIN; RETURN 1; ROLLBACK;"
  )) == Some{
    A.cypher_script{
      [
        A.statement_begin{},
        A.statement_query{
          A.query_single{
            Nil{},
            Some{
              A.cypher_projection{
                False{},
                [A.cypher_return_item{A.expr_literal{A.cypher_integer{1}}, None{}, "1"}],
                None{},
                Nil{},
                None{},
                None{},
              }
            },
          }
        },
        A.statement_rollback{},
      ]
    }
  } : Maybe<&2, A.CypherScript>}

def parses_rollback_script():
  {==}

law empty_script_is_valid:
  {parsed_script_value(parse_script_text(";;")) == Some{A.cypher_script{Nil{}}} : Maybe<&2, A.CypherScript>}

def empty_script_is_valid():
  {==}

law rejects_invalid_script_statement:
  {parsed_script_value(parse_script_text("MATCH")) == None{} : Maybe<&2, A.CypherScript>}

def rejects_invalid_script_statement():
  {==}
