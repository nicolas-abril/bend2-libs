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

# --- Expression entry --------------------------------------------------------

def parsed_value(
  A: Data,
  result: CypherParse<A>
) -> Maybe<&2, A>:
  match result:
    case parse_ok{value, _}:
      Some{value}
    case parse_error{_, _}:
      None{}

def peek_next_token(state: CypherParseState) -> T.CypherToken:
  match state:
    case cypher_parse_state{tokens, _, fallback_offset}:
      match tokens:
        case _ <> rest:
          match rest:
            case Nil{}:
              eof_token(fallback_offset)
            case token <> _:
              token
        case Nil{}:
          eof_token(fallback_offset)

# --- Comma-separated lists -------------------------------------------------------

def parse_comma_list.go(
  ~A: Data,
  ~item: CypherParseState -> CypherParse<A>,
  +fuel: Nat,
  +state: CypherParseState,
  +acc: List<&2, A>,
  comma: Bool
) -> CypherParse<List<&2, A>>:
  match fuel:
    case 0n:
      parse_error{"list fuel exhausted", current_offset(state)}
    case 1n+next_fuel:
      match comma:
        case False{}:
          parse_ok{List.reverse(&2, A, acc), state}
        case True{}:
          parse_bind(
            A,
            List<&2, A>,
            item(advance_state(state)),
            value => +next_state =>
              parse_comma_list.go(
                ~A,
                ~item,
                next_fuel,
                next_state,
                value <> acc,
                token_has_symbol(peek_token(next_state), T.symbol_comma{})
              )
          )

# one or more items, separated by commas
def parse_comma_list(
  ~A: Data,
  ~item: CypherParseState -> CypherParse<A>,
  +state: CypherParseState
) -> CypherParse<List<&2, A>>:
  parse_bind(
    A,
    List<&2, A>,
    item(state),
    value => +next_state =>
      parse_comma_list.go(
        ~A,
        ~item,
        1073741824n,
        next_state,
        [value],
        token_has_symbol(peek_token(next_state), T.symbol_comma{})
      )
  )

# --- Whole inputs ----------------------------------------------------------------

def parse_whole.end(
  -A: Data,
  +what: String,
  token: T.CypherToken,
  value: A,
  +state: CypherParseState
) -> CypherParse<A>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      parse_ok{value, state}
    case _:
      parse_error{String.append("unexpected token after ", what), current_offset(state)}

def parse_whole.lex(
  ~A: Data,
  ~parse: CypherParseState -> CypherParse<A>,
  +what: String,
  result: L.CypherLexResult,
  +text: String
) -> CypherParse<A>:
  match result:
    case L.lex_error{message, offset}:
      parse_error{message, offset}
    case L.lex_ok{tokens}:
      +state : CypherParseState = cypher_parse_state{tokens, 0, U32.from_nat(String.length(text))}
      parse_bind(
        A,
        A,
        parse(state),
        value => +next_state => parse_whole.end(A, what, peek_token(next_state), value, next_state)
      )

# a whole text: lexed, read by `parse`, and nothing after it ("unexpected token after <what>")
def parse_whole(
  ~A: Data,
  ~parse: CypherParseState -> CypherParse<A>,
  +what: String,
  +text: String
) -> CypherParse<A>:
  parse_whole.lex(~A, ~parse, what, L.lex(text), text)

# --- Laws --------------------------------------------------------------------

