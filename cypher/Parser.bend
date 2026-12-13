import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Integer.bend as I

# OpenCypher parser infrastructure and core expression grammar.
#
# This layer provides token-stream state, positioned errors, parser sequencing,
# literals, variables, parameters, property access, unary operators, and
# precedence-correct binary expressions. Higher grammar layers build on it.

type CypherParseState is Data:
  cypher_parse_state{
    tokens: List<&2, T.CypherToken>,
    index: U32,
    fallback_offset: U32,
  }

type CypherParse<A: Data> is Data:
  parse_ok{value: A, state: CypherParseState}
  parse_error{message: String, offset: U32}

# --- State -------------------------------------------------------------------

def eof_token(offset: U32) -> T.CypherToken:
  T.cypher_token{T.token_eof{}, "", offset}

def peek_token(state: CypherParseState) -> T.CypherToken:
  match state:
    case cypher_parse_state{tokens, _, fallback_offset}:
      match tokens:
        case Nil{}:
          eof_token(fallback_offset)
        case token <> _:
          token

def advance_state(state: CypherParseState) -> CypherParseState:
  match state:
    case cypher_parse_state{tokens, index, fallback_offset}:
      match tokens:
        case Nil{}:
          state
        case _ <> rest:
          cypher_parse_state{rest, U32.add(index, 1), fallback_offset}

def token_offset(token: T.CypherToken) -> U32:
  match token:
    case T.cypher_token{_, _, offset}:
      offset

def current_offset(state: CypherParseState) -> U32:
  token_offset(peek_token(state))

# --- Source text ---------------------------------------------------------------

def spaces(+count: Nat) -> String:
  match count:
    case 0n:
      ""
    case 1n+more:
      " " ++ spaces(more)

# The source text of the first `count` tokens, the gaps between them as spaces.
def tokens_text(tokens: List<&2, T.CypherToken>, +count: Nat, +previous_end: U32, +first: Bool) -> String:
  match tokens:
    case Nil{}:
      ""
    case T.cypher_token{_, +text, +offset} <> rest:
      match count:
        case 0n:
          ""
        case 1n+more:
          # a token's text can be longer than its source (.5 reads as "0.5"), so
          # the gap is clamped at 0: U32.sub would wrap to ~4e9 spaces
          Bool.pick(String, first, "", spaces(U32.to_nat(Bool.pick(U32, U32.is_lt(offset, previous_end), 0, U32.sub(offset, previous_end)))))
            ++ text
            ++ tokens_text(rest, more, U32.add(offset, U32.from_nat(String.length(text))), False{})

# The source text consumed between two parse states.
def consumed_text(before: CypherParseState, after: CypherParseState) -> String:
  match before after:
    case cypher_parse_state{tokens, start, _} cypher_parse_state{_, end, _}:
      tokens_text(tokens, U32.to_nat(U32.sub(end, start)), 0, True{})

# --- Sequencing --------------------------------------------------------------

def parse_bind(
  A: Data,
  B: Data,
  result: CypherParse<A>,
  next: A -> CypherParseState -> CypherParse<B>
) -> CypherParse<B>:
  match result:
    case parse_error{message, offset}:
      parse_error{message, offset}
    case parse_ok{value, state}:
      next(value, state)

def parse_map(
  A: Data,
  B: Data,
  result: CypherParse<A>,
  fun: A -> B
) -> CypherParse<B>:
  match result:
    case parse_error{message, offset}:
      parse_error{message, offset}
    case parse_ok{value, state}:
      parse_ok{fun(value), state}

# --- Token equality ----------------------------------------------------------

def symbol_eq(left: T.CypherSymbol, right: T.CypherSymbol) -> Bool:
  match left right:
    case T.symbol_lparen{} T.symbol_lparen{}:
      True{}
    case T.symbol_rparen{} T.symbol_rparen{}:
      True{}
    case T.symbol_lbracket{} T.symbol_lbracket{}:
      True{}
    case T.symbol_rbracket{} T.symbol_rbracket{}:
      True{}
    case T.symbol_lbrace{} T.symbol_lbrace{}:
      True{}
    case T.symbol_rbrace{} T.symbol_rbrace{}:
      True{}
    case T.symbol_colon{} T.symbol_colon{}:
      True{}
    case T.symbol_comma{} T.symbol_comma{}:
      True{}
    case T.symbol_dot{} T.symbol_dot{}:
      True{}
    case T.symbol_dot_dot{} T.symbol_dot_dot{}:
      True{}
    case T.symbol_semicolon{} T.symbol_semicolon{}:
      True{}
    case T.symbol_plus{} T.symbol_plus{}:
      True{}
    case T.symbol_minus{} T.symbol_minus{}:
      True{}
    case T.symbol_star{} T.symbol_star{}:
      True{}
    case T.symbol_slash{} T.symbol_slash{}:
      True{}
    case T.symbol_percent{} T.symbol_percent{}:
      True{}
    case T.symbol_caret{} T.symbol_caret{}:
      True{}
    case T.symbol_lt{} T.symbol_lt{}:
      True{}
    case T.symbol_gt{} T.symbol_gt{}:
      True{}
    case T.symbol_eq{} T.symbol_eq{}:
      True{}
    case T.symbol_neq{} T.symbol_neq{}:
      True{}
    case T.symbol_le{} T.symbol_le{}:
      True{}
    case T.symbol_ge{} T.symbol_ge{}:
      True{}
    case T.symbol_arrow_right{} T.symbol_arrow_right{}:
      True{}
    case T.symbol_arrow_left{} T.symbol_arrow_left{}:
      True{}
    case T.symbol_dash_dash{} T.symbol_dash_dash{}:
      True{}
    case T.symbol_pipe{} T.symbol_pipe{}:
      True{}
    case T.symbol_amp{} T.symbol_amp{}:
      True{}
    case T.symbol_dollar{} T.symbol_dollar{}:
      True{}
    case T.symbol_bang{} T.symbol_bang{}:
      True{}
    case _ _:
      False{}

def keyword_eq(left: T.CypherKeyword, right: T.CypherKeyword) -> Bool:
  match left right:
    case T.keyword_not{} T.keyword_not{}:
      True{}
    case T.keyword_null{} T.keyword_null{}:
      True{}
    case T.keyword_true{} T.keyword_true{}:
      True{}
    case T.keyword_false{} T.keyword_false{}:
      True{}
    case T.keyword_and{} T.keyword_and{}:
      True{}
    case T.keyword_or{} T.keyword_or{}:
      True{}
    case T.keyword_with{} T.keyword_with{}:
      True{}
    case T.keyword_xor{} T.keyword_xor{}:
      True{}
    case T.keyword_in{} T.keyword_in{}:
      True{}
    case T.keyword_is{} T.keyword_is{}:
      True{}
    case T.keyword_starts{} T.keyword_starts{}:
      True{}
    case T.keyword_ends{} T.keyword_ends{}:
      True{}
    case T.keyword_contains{} T.keyword_contains{}:
      True{}
    case T.keyword_on{} T.keyword_on{}:
      True{}
    case T.keyword_case{} T.keyword_case{}:
      True{}
    case T.keyword_when{} T.keyword_when{}:
      True{}
    case T.keyword_then{} T.keyword_then{}:
      True{}
    case T.keyword_else{} T.keyword_else{}:
      True{}
    case T.keyword_end{} T.keyword_end{}:
      True{}
    case T.keyword_match{} T.keyword_match{}:
      True{}
    case T.keyword_optional{} T.keyword_optional{}:
      True{}
    case T.keyword_where{} T.keyword_where{}:
      True{}
    case T.keyword_return{} T.keyword_return{}:
      True{}
    case T.keyword_distinct{} T.keyword_distinct{}:
      True{}
    case T.keyword_order{} T.keyword_order{}:
      True{}
    case T.keyword_by{} T.keyword_by{}:
      True{}
    case T.keyword_skip{} T.keyword_skip{}:
      True{}
    case T.keyword_limit{} T.keyword_limit{}:
      True{}
    case T.keyword_asc{} T.keyword_asc{}:
      True{}
    case T.keyword_ascending{} T.keyword_ascending{}:
      True{}
    case T.keyword_desc{} T.keyword_desc{}:
      True{}
    case T.keyword_descending{} T.keyword_descending{}:
      True{}
    case T.keyword_union{} T.keyword_union{}:
      True{}
    case T.keyword_all{} T.keyword_all{}:
      True{}
    case T.keyword_create{} T.keyword_create{}:
      True{}
    case T.keyword_merge{} T.keyword_merge{}:
      True{}
    case T.keyword_set{} T.keyword_set{}:
      True{}
    case T.keyword_delete{} T.keyword_delete{}:
      True{}
    case T.keyword_detach{} T.keyword_detach{}:
      True{}
    case T.keyword_remove{} T.keyword_remove{}:
      True{}
    case T.keyword_foreach{} T.keyword_foreach{}:
      True{}
    case T.keyword_unwind{} T.keyword_unwind{}:
      True{}
    case T.keyword_call{} T.keyword_call{}:
      True{}
    case T.keyword_yield{} T.keyword_yield{}:
      True{}
    case T.keyword_as{} T.keyword_as{}:
      True{}
    case T.keyword_begin{} T.keyword_begin{}:
      True{}
    case T.keyword_commit{} T.keyword_commit{}:
      True{}
    case T.keyword_rollback{} T.keyword_rollback{}:
      True{}
    case T.keyword_transaction{} T.keyword_transaction{}:
      True{}
    case _ _:
      False{}

def token_has_symbol(token: T.CypherToken, symbol: T.CypherSymbol) -> Bool:
  match token:
    case T.cypher_token{T.token_symbol{actual}, _, _}:
      symbol_eq(actual, symbol)
    case _:
      False{}

def token_has_keyword(token: T.CypherToken, keyword: T.CypherKeyword) -> Bool:
  match token:
    case T.cypher_token{T.token_keyword{actual}, _, _}:
      keyword_eq(actual, keyword)
    case _:
      False{}

# The reserved words of the openCypher grammar: clause heads, operators,
# and literals that keep their structural meaning everywhere. Every other
# keyword is context-dependent and usable as an identifier, label, alias,
# or property key.
def keyword_is_reserved(keyword: T.CypherKeyword) -> Bool:
  match keyword:
    case T.keyword_all{}:
      True{}
    case T.keyword_and{}:
      True{}
    case T.keyword_asc{}:
      True{}
    case T.keyword_ascending{}:
      True{}
    case T.keyword_as{}:
      True{}
    case T.keyword_assert{}:
      True{}
    case T.keyword_by{}:
      True{}
    case T.keyword_call{}:
      True{}
    case T.keyword_case{}:
      True{}
    case T.keyword_contains{}:
      True{}
    case T.keyword_create{}:
      True{}
    case T.keyword_csv{}:
      True{}
    case T.keyword_cypher{}:
      True{}
    case T.keyword_delete{}:
      True{}
    case T.keyword_desc{}:
      True{}
    case T.keyword_descending{}:
      True{}
    case T.keyword_detach{}:
      True{}
    case T.keyword_distinct{}:
      True{}
    case T.keyword_else{}:
      True{}
    case T.keyword_ends{}:
      True{}
    case T.keyword_explain{}:
      True{}
    case T.keyword_false{}:
      True{}
    case T.keyword_foreach{}:
      True{}
    case T.keyword_in{}:
      True{}
    case T.keyword_index{}:
      True{}
    case T.keyword_is{}:
      True{}
    case T.keyword_join{}:
      True{}
    case T.keyword_limit{}:
      True{}
    case T.keyword_load{}:
      True{}
    case T.keyword_match{}:
      True{}
    case T.keyword_merge{}:
      True{}
    case T.keyword_not{}:
      True{}
    case T.keyword_null{}:
      True{}
    case T.keyword_on{}:
      True{}
    case T.keyword_optional{}:
      True{}
    case T.keyword_or{}:
      True{}
    case T.keyword_order{}:
      True{}
    case T.keyword_periodic{}:
      True{}
    case T.keyword_profile{}:
      True{}
    case T.keyword_remove{}:
      True{}
    case T.keyword_return{}:
      True{}
    case T.keyword_set{}:
      True{}
    case T.keyword_skip{}:
      True{}
    case T.keyword_starts{}:
      True{}
    case T.keyword_then{}:
      True{}
    case T.keyword_true{}:
      True{}
    case T.keyword_union{}:
      True{}
    case T.keyword_unique{}:
      True{}
    case T.keyword_unwind{}:
      True{}
    case T.keyword_use{}:
      True{}
    case T.keyword_when{}:
      True{}
    case T.keyword_where{}:
      True{}
    case T.keyword_with{}:
      True{}
    case T.keyword_xor{}:
      True{}
    case T.keyword_yield{}:
      True{}
    case _:
      False{}

def token_identifier(token: T.CypherToken) -> Maybe<&2, String>:
  match token:
    case T.cypher_token{T.token_identifier{value}, _, _}:
      Some{value}
    case T.cypher_token{T.token_backtick_identifier{value}, _, _}:
      Some{value}
    case T.cypher_token{T.token_keyword{keyword}, text, _}:
      Bool.pick(Maybe<&2, String>, keyword_is_reserved(keyword), None{}, Some{text})
    case _:
      None{}

# --- Expectations ------------------------------------------------------------

def expect_symbol_result(
  matches: Bool,
  +state: CypherParseState,
  symbol: T.CypherSymbol
) -> CypherParse<Unit>:
  match matches:
    case True{}:
      parse_ok{Unit{}, advance_state(state)}
    case False{}:
      parse_error{"expected symbol", current_offset(state)}

def expect_symbol(
  +state: CypherParseState,
  +symbol: T.CypherSymbol
) -> CypherParse<Unit>:
  expect_symbol_result(token_has_symbol(peek_token(state), symbol), state, symbol)

def expect_keyword_result(
  matches: Bool,
  +state: CypherParseState,
  keyword: T.CypherKeyword
) -> CypherParse<Unit>:
  match matches:
    case True{}:
      parse_ok{Unit{}, advance_state(state)}
    case False{}:
      parse_error{"expected keyword", current_offset(state)}

def expect_keyword(
  +state: CypherParseState,
  +keyword: T.CypherKeyword
) -> CypherParse<Unit>:
  expect_keyword_result(token_has_keyword(peek_token(state), keyword), state, keyword)

def parse_identifier_result(
  result: Maybe<&2, String>,
  +state: CypherParseState
) -> CypherParse<String>:
  match result:
    case Some{value}:
      parse_ok{value, advance_state(state)}
    case None{}:
      parse_error{"expected identifier", current_offset(state)}

def token_is_word(+token: T.CypherToken, +word: String) -> Bool:
  match token:
    case T.cypher_token{T.token_identifier{_}, text, _}:
      String.eq(String.to_lower(text), word)
    case _:
      False{}

def parse_identifier(+state: CypherParseState) -> CypherParse<String>:
  parse_identifier_result(token_identifier(peek_token(state)), state)

# A schema name (label, relationship type, property or map key) may be any
# keyword, reserved ones included: {null: 1}, [:CONTAINS], n.`END` or n.count.
def token_schema_name(+token: T.CypherToken) -> Maybe<&2, String>:
  match token:
    case T.cypher_token{T.token_keyword{_}, text, _}:
      Some{text}
    case _:
      token_identifier(token)

def parse_schema_name(+state: CypherParseState) -> CypherParse<String>:
  parse_identifier_result(token_schema_name(peek_token(state)), state)

# --- Literal atoms -----------------------------------------------------------

def integer_atom_result(
  result: Maybe<&2, A.CypherValue>,
  +state: CypherParseState
) -> CypherParse<A.CypherExpr>:
  match result:
    case Some{value}:
      parse_ok{A.expr_literal{value}, advance_state(state)}
    case None{}:
      parse_error{"invalid integer literal", current_offset(state)}

def keyword_atom_result(
  keyword: T.CypherKeyword,
  +state: CypherParseState
) -> CypherParse<A.CypherExpr>:
  match keyword:
    case T.keyword_null{}:
      parse_ok{A.expr_literal{A.cypher_null{}}, advance_state(state)}
    case T.keyword_true{}:
      parse_ok{A.expr_literal{A.cypher_bool{True{}}}, advance_state(state)}
    case T.keyword_false{}:
      parse_ok{A.expr_literal{A.cypher_bool{False{}}}, advance_state(state)}
    case _:
      parse_error{"expected literal", current_offset(state)}

def token_atom(
  token: T.CypherToken,
  +state: CypherParseState
) -> CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_keyword{+keyword}, text, _}:
      Bool.pick(
        CypherParse<A.CypherExpr>,
        keyword_is_reserved(keyword),
        keyword_atom_result(keyword, state),
        parse_ok{A.expr_variable{text}, advance_state(state)}
      )
    case T.cypher_token{T.token_integer{text}, _, _}:
      integer_atom_result(I.parse_integer_text(text), state)
    case T.cypher_token{T.token_float{_}, _, _}:
      parse_error{"float literals are not implemented in this parser layer", current_offset(state)}
    case T.cypher_token{T.token_string{value}, _, _}:
      parse_ok{A.expr_literal{A.cypher_string{value}}, advance_state(state)}
    case T.cypher_token{T.token_bytes{value}, _, _}:
      parse_ok{A.expr_literal{A.cypher_bytes{value}}, advance_state(state)}
    case T.cypher_token{T.token_parameter{value}, _, _}:
      parse_ok{A.expr_parameter{value}, advance_state(state)}
    case T.cypher_token{T.token_identifier{value}, _, _}:
      parse_ok{A.expr_variable{value}, advance_state(state)}
    case T.cypher_token{T.token_backtick_identifier{value}, _, _}:
      parse_ok{A.expr_variable{value}, advance_state(state)}
    case _:
      parse_error{"expected expression", current_offset(state)}

# --- Postfix properties ------------------------------------------------------

def parse_postfix_go(
  +fuel: Nat,
  +state: CypherParseState,
  expr: A.CypherExpr,
  token: T.CypherToken
) -> CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      parse_error{"expression fuel exhausted", current_offset(state)}
    case 1n+next_fuel:
      match token:
        case T.cypher_token{T.token_symbol{T.symbol_dot{}}, _, _}:
          parse_bind(
            String,
            A.CypherExpr,
            parse_identifier(advance_state(state)),
            name => +next_state => parse_postfix_go(
              next_fuel,
              next_state,
              A.expr_property{expr, name},
              peek_token(next_state)
            )
          )
        case _:
          parse_ok{expr, state}

def parse_postfix(
  +state: CypherParseState,
  fuel: Nat
) -> CypherParse<A.CypherExpr>:
  parse_bind(
    A.CypherExpr,
    A.CypherExpr,
    token_atom(peek_token(state), state),
    expr => +next_state => parse_postfix_go(
      fuel,
      next_state,
      expr,
      peek_token(next_state)
    )
  )

# --- Unary operators ---------------------------------------------------------

def negative_integer_value(token: T.CypherToken) -> Maybe<&2, A.CypherValue>:
  match token:
    case T.cypher_token{T.token_integer{text}, _, _}:
      I.parse_integer_text("-" ++ text)
    case _:
      None{}

def integer_literal_missing(result: Maybe<&2, A.CypherValue>) -> Bool:
  match result:
    case None{}:
      True{}
    case Some{_}:
      False{}

def negative_integer_requires_literal(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_integer{text}, _, _}:
      integer_literal_missing(I.parse_integer_text(text))
    case _:
      False{}

def negative_integer_atom_result(
  result: Maybe<&2, A.CypherValue>,
  token: T.CypherToken,
  +state: CypherParseState
) -> CypherParse<A.CypherExpr>:
  match result:
    case Some{number}:
      parse_ok{A.expr_literal{number}, advance_state(state)}
    case None{}:
      parse_error{"invalid integer literal", token_offset(token)}

def unary_op_from_token(token: T.CypherToken) -> Maybe<&2, A.CypherUnaryOp>:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_not{}}, _, _}:
      Some{A.unary_not{}}
    case T.cypher_token{T.token_symbol{T.symbol_plus{}}, _, _}:
      Some{A.unary_plus{}}
    case T.cypher_token{T.token_symbol{T.symbol_minus{}}, _, _}:
      Some{A.unary_minus{}}
    case _:
      None{}

def parse_unary_go(
  +fuel: Nat,
  +state: CypherParseState,
  op: Maybe<&2, A.CypherUnaryOp>
) -> CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      parse_error{"expression fuel exhausted", current_offset(state)}
    case 1n+next_fuel:
      match op:
        case Some{+operator}:
          match operator:
            case A.unary_minus{}:
              +next_state = advance_state(state)
              +next_token = peek_token(next_state)
              Bool.pick(
                CypherParse<A.CypherExpr>,
                negative_integer_requires_literal(next_token),
                negative_integer_atom_result(negative_integer_value(next_token), next_token, next_state),
                parse_bind(
                  A.CypherExpr,
                  A.CypherExpr,
                  parse_unary_go(
                    next_fuel,
                    next_state,
                    unary_op_from_token(peek_token(next_state))
                  ),
                  arg => after_arg => parse_ok{A.expr_unary{operator, arg}, after_arg}
                )
              )
            case _:
              +next_state = advance_state(state)
              parse_bind(
                A.CypherExpr,
                A.CypherExpr,
                parse_unary_go(
                  next_fuel,
                  next_state,
                  unary_op_from_token(peek_token(next_state))
                ),
                arg => after_arg => parse_ok{A.expr_unary{operator, arg}, after_arg}
              )
        case None{}:
          parse_postfix(state, next_fuel)

def parse_unary(
  +state: CypherParseState,
  fuel: Nat
) -> CypherParse<A.CypherExpr>:
  parse_unary_go(fuel, state, unary_op_from_token(peek_token(state)))

# --- Binary operators --------------------------------------------------------

def binary_op_from_token(token: T.CypherToken) -> Maybe<&2, A.CypherBinaryOp>:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_or{}}, _, _}:
      Some{A.binary_or{}}
    case T.cypher_token{T.token_keyword{T.keyword_xor{}}, _, _}:
      Some{A.binary_xor{}}
    case T.cypher_token{T.token_keyword{T.keyword_and{}}, _, _}:
      Some{A.binary_and{}}
    case T.cypher_token{T.token_symbol{T.symbol_eq{}}, _, _}:
      Some{A.binary_eq{}}
    case T.cypher_token{T.token_symbol{T.symbol_neq{}}, _, _}:
      Some{A.binary_neq{}}
    case T.cypher_token{T.token_symbol{T.symbol_lt{}}, _, _}:
      Some{A.binary_lt{}}
    case T.cypher_token{T.token_symbol{T.symbol_le{}}, _, _}:
      Some{A.binary_le{}}
    case T.cypher_token{T.token_symbol{T.symbol_gt{}}, _, _}:
      Some{A.binary_gt{}}
    case T.cypher_token{T.token_symbol{T.symbol_ge{}}, _, _}:
      Some{A.binary_ge{}}
    case T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
      Some{A.binary_in{}}
    case T.cypher_token{T.token_keyword{T.keyword_starts{}}, _, _}:
      Some{A.binary_starts_with{}}
    case T.cypher_token{T.token_keyword{T.keyword_ends{}}, _, _}:
      Some{A.binary_ends_with{}}
    case T.cypher_token{T.token_keyword{T.keyword_contains{}}, _, _}:
      Some{A.binary_contains{}}
    case T.cypher_token{T.token_keyword{T.keyword_is{}}, _, _}:
      Some{A.binary_is_null{}}
    case T.cypher_token{T.token_symbol{T.symbol_plus{}}, _, _}:
      Some{A.binary_add{}}
    case T.cypher_token{T.token_symbol{T.symbol_minus{}}, _, _}:
      Some{A.binary_sub{}}
    case T.cypher_token{T.token_symbol{T.symbol_star{}}, _, _}:
      Some{A.binary_mul{}}
    case T.cypher_token{T.token_symbol{T.symbol_slash{}}, _, _}:
      Some{A.binary_div{}}
    case T.cypher_token{T.token_symbol{T.symbol_percent{}}, _, _}:
      Some{A.binary_mod{}}
    case T.cypher_token{T.token_symbol{T.symbol_caret{}}, _, _}:
      Some{A.binary_pow{}}
    case _:
      None{}

# openCypher 9: OR < XOR < AND < comparison < IN / STARTS WITH / ENDS WITH /
# CONTAINS / IS [NOT] NULL < + - < * / % < ^ (so a = b IS NULL is a = (b IS NULL))
def binary_precedence(op: A.CypherBinaryOp) -> U32:
  match op:
    case A.binary_or{}:
      1
    case A.binary_xor{}:
      2
    case A.binary_and{}:
      3
    case A.binary_eq{}:
      4
    case A.binary_neq{}:
      4
    case A.binary_lt{}:
      4
    case A.binary_le{}:
      4
    case A.binary_gt{}:
      4
    case A.binary_ge{}:
      4
    case A.binary_in{}:
      5
    case A.binary_starts_with{}:
      5
    case A.binary_ends_with{}:
      5
    case A.binary_contains{}:
      5
    case A.binary_is_null{}:
      5
    case A.binary_is_not_null{}:
      5
    case A.binary_add{}:
      6
    case A.binary_sub{}:
      6
    case A.binary_mul{}:
      7
    case A.binary_div{}:
      7
    case A.binary_mod{}:
      7
    case A.binary_pow{}:
      8
    case _:
      0

def binary_accepted(
  op: Maybe<&2, A.CypherBinaryOp>,
  minimum: U32
) -> Bool:
  match op:
    case None{}:
      False{}
    case Some{operator}:
      U32.is_ge(binary_precedence(operator), minimum)

def parse_binary_go(
  +fuel: Nat,
  accepted: Bool,
  +state: CypherParseState,
  left: A.CypherExpr,
  +minimum: U32,
  op: Maybe<&2, A.CypherBinaryOp>
) -> CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      parse_error{"expression fuel exhausted", current_offset(state)}
    case 1n+next_fuel:
      match accepted:
        case False{}:
          parse_ok{left, state}
        case True{}:
          match op:
            case None{}:
              parse_ok{left, state}
            case Some{+operator}:
              +precedence = binary_precedence(operator)
              +right_minimum = U32.add(precedence, 1)
              parse_bind(
                A.CypherExpr,
                A.CypherExpr,
                parse_unary(advance_state(state), next_fuel),
                right => +after_right =>
                  +right_op = binary_op_from_token(peek_token(after_right))
                  parse_bind(
                    A.CypherExpr,
                    A.CypherExpr,
                    parse_binary_go(
                      next_fuel,
                      binary_accepted(right_op, right_minimum),
                      after_right,
                      right,
                      right_minimum,
                      right_op
                    ),
                    full_right => +after_full =>
                      +combined : A.CypherExpr = A.expr_binary{operator, left, full_right}
                      +next_op = binary_op_from_token(peek_token(after_full))
                      parse_binary_go(
                        next_fuel,
                        binary_accepted(next_op, minimum),
                        after_full,
                        combined,
                        minimum,
                        next_op
                      )
                  )
              )

# --- Expression entry --------------------------------------------------------

def parse_expression(
  +state: CypherParseState,
  +fuel: Nat
) -> CypherParse<A.CypherExpr>:
  parse_bind(
    A.CypherExpr,
    A.CypherExpr,
    parse_unary(state, fuel),
    left => +next_state =>
      +op = binary_op_from_token(peek_token(next_state))
      parse_binary_go(
        fuel,
        binary_accepted(op, 1),
        next_state,
        left,
        1,
        op
      )
  )

def parse_expression_end_token(
  token: T.CypherToken,
  expr: A.CypherExpr,
  +state: CypherParseState
) -> CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      parse_ok{expr, state}
    case _:
      parse_error{"unexpected token after expression", current_offset(state)}

def parse_expression_end(
  expr: A.CypherExpr,
  +state: CypherParseState
) -> CypherParse<A.CypherExpr>:
  parse_expression_end_token(peek_token(state), expr, state)

def parse_expression_lex(
  result: L.CypherLexResult,
  +text: String
) -> CypherParse<A.CypherExpr>:
  match result:
    case L.lex_error{message, offset}:
      parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +state : CypherParseState = cypher_parse_state{tokens, 0, fallback}
      parse_bind(
        A.CypherExpr,
        A.CypherExpr,
        parse_expression(state, 1073741824n),
        expr => next_state => parse_expression_end(expr, next_state)
      )

def parse_expression_text(+text: String) -> CypherParse<A.CypherExpr>:
  parse_expression_lex(L.lex(text), text)

# --- Laws --------------------------------------------------------------------

law parses_wide_integer_literal:
  {parse_expression_text("9223372036854775807") == parse_ok{
    A.expr_literal{A.cypher_wide_integer{False{}, 2147483647, 4294967295}},
    cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 19}],
      1,
      19,
    },
  } : CypherParse<A.CypherExpr>}

def parses_wide_integer_literal():
  {==}

law parses_minimum_integer_literal:
  {parse_expression_text("-9223372036854775808") == parse_ok{
    A.expr_literal{A.cypher_wide_integer{True{}, 2147483648, 0}},
    cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 20}],
      2,
      20,
    },
  } : CypherParse<A.CypherExpr>}

def parses_minimum_integer_literal():
  {==}

law rejects_integer_literal_overflow:
  {parse_expression_text("9223372036854775808") == parse_error{"invalid integer literal", 0} : CypherParse<A.CypherExpr>}

def rejects_integer_literal_overflow():
  {==}

law parses_integer_literal:
  {parse_expression_text("42") == parse_ok{
    A.expr_literal{A.cypher_integer{42}},
    cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 2}],
      1,
      2,
    },
  } : CypherParse<A.CypherExpr>}

def parses_integer_literal():
  {==}

law parses_property_expression:
  {parse_expression_text("a.name") == parse_ok{
    A.expr_property{A.expr_variable{"a"}, "name"},
    cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 6}],
      3,
      6,
    },
  } : CypherParse<A.CypherExpr>}

def parses_property_expression():
  {==}

law parses_binary_precedence:
  {parse_expression_text("a+b*c") == parse_ok{
    A.expr_binary{
      A.binary_add{},
      A.expr_variable{"a"},
      A.expr_binary{
        A.binary_mul{},
        A.expr_variable{"b"},
        A.expr_variable{"c"},
      },
    },
    cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      5,
      5,
    },
  } : CypherParse<A.CypherExpr>}

def parses_binary_precedence():
  {==}

law parses_unary_expression:
  {parse_expression_text("NOT a") == parse_ok{
    A.expr_unary{
      A.unary_not{},
      A.expr_variable{"a"},
    },
    cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      2,
      5,
    },
  } : CypherParse<A.CypherExpr>}

def parses_unary_expression():
  {==}

law rejects_incomplete_expression:
  {parse_expression_text("a +") == parse_error{"expected expression", 3} : CypherParse<A.CypherExpr>}

def rejects_incomplete_expression():
  {==}
