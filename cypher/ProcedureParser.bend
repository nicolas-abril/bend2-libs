import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./ExtendedParser.bend as E

# Procedure-call parser.
#
# Supports standalone CALL clauses with an optional namespace, extended
# expression arguments, YIELD items with optional aliases, and an optional WHERE
# predicate. Every failure is represented by a positioned CypherParse error.

# --- Fuel --------------------------------------------------------------------

# --- Arguments ---------------------------------------------------------------

def parse_procedure_arguments_finish(
  token: T.CypherToken,
  +acc: List<&2, A.CypherExpr>,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
      P.parse_ok{acc, P.advance_state(state)}
    case _:
      P.parse_error{"expected ',' or ')'", P.current_offset(state)}

def parse_procedure_arguments_start(
  token: T.CypherToken,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
      P.parse_ok{Nil{}, P.advance_state(state)}
    case _:
      P.parse_bind(
        List<&2, A.CypherExpr>,
        List<&2, A.CypherExpr>,
        P.parse_comma_list(~A.CypherExpr, ~(state => E.parse_extended_expression(state, 1073741824n)), state),
        arguments => +after => parse_procedure_arguments_finish(P.peek_token(after), arguments, after)
      )

# Without parentheses (`CALL ns.proc`) the arguments are implicit: the
# parameters named like the procedure's inputs, marked by a lone `*`.
def parse_procedure_arguments_open(
  has_paren: Bool,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  match has_paren:
    case True{}:
      P.parse_bind(
        Unit,
        List<&2, A.CypherExpr>,
        P.expect_symbol(state, T.symbol_lparen{}),
        _ => +after_open =>
          parse_procedure_arguments_start(P.peek_token(after_open), fuel, after_open)
      )
    case False{}:
      P.parse_ok{[A.expr_star{}], state}

def parse_procedure_arguments(
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  parse_procedure_arguments_open(
    P.token_has_symbol(P.peek_token(state), T.symbol_lparen{}),
    fuel,
    state
  )

# --- YIELD -------------------------------------------------------------------

def parse_yield_item_alias(
  as_keyword: Bool,
  name: String,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherYieldItem>:
  match as_keyword:
    case True{}:
      P.parse_bind(
        String,
        A.CypherYieldItem,
        P.parse_identifier(P.advance_state(state)),
        alias => +next_state =>
          P.parse_ok{A.cypher_yield_item{name, Some{alias}}, next_state}
      )
    case False{}:
      P.parse_ok{A.cypher_yield_item{name, None{}}, state}

def parse_yield_item(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherYieldItem>:
  P.parse_bind(
    String,
    A.CypherYieldItem,
    P.parse_identifier(state),
    name => +next_state =>
      parse_yield_item_alias(
        P.token_has_keyword(P.peek_token(next_state), T.keyword_as{}),
        name,
        next_state
      )
  )

def parse_yield_items_star(
  star: Bool,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherYieldItem>>:
  match star:
    case True{}:
      P.parse_ok{[A.cypher_yield_item{"*", None{}}], P.advance_state(state)}
    case False{}:
      P.parse_comma_list(~A.CypherYieldItem, ~(state => parse_yield_item(state)), state)

def parse_yield_items(
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherYieldItem>>:
  parse_yield_items_star(P.token_has_symbol(P.peek_token(state), T.symbol_star{}), fuel, state)

def parse_procedure_is_yield(
  yield_keyword: Bool,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherYieldItem>>:
  match yield_keyword:
    case True{}:
      parse_yield_items(fuel, P.advance_state(state))
    case False{}:
      P.parse_ok{Nil{}, state}

# --- WHERE -------------------------------------------------------------------

def parse_procedure_where_expression(
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  P.parse_bind(
    A.CypherExpr,
    Maybe<&2, A.CypherExpr>,
    E.parse_extended_expression(state, fuel),
    expression => +next_state => P.parse_ok{Some{expression}, next_state}
  )

def parse_procedure_is_where(
  where_keyword: Bool,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  match where_keyword:
    case True{}:
      parse_procedure_where_expression(fuel, P.advance_state(state))
    case False{}:
      P.parse_ok{None{}, state}

def parse_procedure_where(
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<Maybe<&2, A.CypherExpr>>:
  parse_procedure_is_where(
    P.token_has_keyword(P.peek_token(state), T.keyword_where{}),
    fuel,
    state
  )

# --- Calls -------------------------------------------------------------------

def parse_procedure_after_yield(
  namespace: Maybe<&2, String>,
  name: String,
  args: List<&2, A.CypherExpr>,
  yield_items: List<&2, A.CypherYieldItem>,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherProcedureCall>:
  P.parse_bind(
    Maybe<&2, A.CypherExpr>,
    A.CypherProcedureCall,
    parse_procedure_where(fuel, state),
    where_expr => +next_state =>
      P.parse_ok{
        A.cypher_procedure_call{namespace, name, args, yield_items, where_expr},
        next_state,
      }
  )

def parse_procedure_after_arguments(
  namespace: Maybe<&2, String>,
  name: String,
  args: List<&2, A.CypherExpr>,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherProcedureCall>:
  P.parse_bind(
    List<&2, A.CypherYieldItem>,
    A.CypherProcedureCall,
    parse_procedure_is_yield(
      P.token_has_keyword(P.peek_token(state), T.keyword_yield{}),
      fuel,
      state
    ),
    yield_items => +next_state =>
      parse_procedure_after_yield(namespace, name, args, yield_items, fuel, next_state)
  )

def parse_procedure_after_name(
  namespace: Maybe<&2, String>,
  name: String,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherProcedureCall>:
  P.parse_bind(
    List<&2, A.CypherExpr>,
    A.CypherProcedureCall,
    parse_procedure_arguments(fuel, state),
    args => +next_state =>
      parse_procedure_after_arguments(namespace, name, args, fuel, next_state)
  )

def parse_procedure_dotted_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +namespace: String
) -> P.CypherParse<A.CypherProcedureCall>:
  match fuel:
    case 0n:
      P.parse_error{"procedure namespace fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      P.parse_bind(
        String,
        A.CypherProcedureCall,
        P.parse_identifier(state),
        +segment => +next_state =>
          Bool.pick(
            P.CypherParse<A.CypherProcedureCall>,
            P.token_has_symbol(P.peek_token(next_state), T.symbol_dot{}),
            parse_procedure_dotted_go(
              next_fuel,
              P.advance_state(next_state),
              String.append(namespace, String.append(".", segment))
            ),
            parse_procedure_after_name(Some{namespace}, segment, next_fuel, next_state)
          )
      )

def parse_procedure_qualified_name(
  dotted: Bool,
  namespace: String,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherProcedureCall>:
  match dotted:
    case True{}:
      parse_procedure_dotted_go(fuel, P.advance_state(state), namespace)
    case False{}:
      parse_procedure_after_name(None{}, namespace, fuel, state)

def parse_procedure_unqualified_name(
  name: String,
  +fuel: Nat,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherProcedureCall>:
  parse_procedure_qualified_name(
    P.token_has_symbol(P.peek_token(state), T.symbol_dot{}),
    name,
    fuel,
    state
  )

def parse_procedure_call(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherProcedureCall>:
  P.parse_bind(
    Unit,
    A.CypherProcedureCall,
    P.expect_keyword(state, T.keyword_call{}),
    _ => +after_call =>
      P.parse_bind(
        String,
        A.CypherProcedureCall,
        P.parse_identifier(after_call),
        name => +next_state =>
          parse_procedure_unqualified_name(name, fuel, next_state)
      )
  )

# --- Reading-clause and text entry points ------------------------------------

def parse_call_clause(
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherReadingClause>:
  P.parse_map(
    A.CypherProcedureCall,
    A.CypherReadingClause,
    parse_procedure_call(state, 1073741824n),
    call => A.clause_call{call}
  )
