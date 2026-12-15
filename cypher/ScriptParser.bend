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

def skip_transaction_suffix(
  +state: P.CypherParseState
) -> P.CypherParseState:
  Bool.pick(
    P.CypherParseState,
    P.token_has_keyword(P.peek_token(state), T.keyword_transaction{}),
    P.advance_state(state),
    state
  )

# BEGIN, COMMIT or ROLLBACK (the keyword was seen): the statement
def parse_transaction_statement(
  +state: P.CypherParseState,
  statement: A.CypherStatement
) -> P.CypherParse<A.CypherStatement>:
  P.parse_ok{statement, skip_transaction_suffix(P.advance_state(state))}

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
      parse_transaction_statement(state, A.statement_begin{})
    case statement_start_commit{}:
      parse_transaction_statement(state, A.statement_commit{})
    case statement_start_rollback{}:
      parse_transaction_statement(state, A.statement_rollback{})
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

def parse_script_text(+text: String) -> P.CypherParse<A.CypherScript>:
  P.parse_whole(~A.CypherScript, ~(+state => parse_script_go(1073741824n, state, Nil{}, P.peek_token(state))), "script", text)

def parsed_script_value(
  result: P.CypherParse<A.CypherScript>
) -> Maybe<&2, A.CypherScript>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}
