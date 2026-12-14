import Base
import ./Float64.bend as FL
import ./Temporal.bend as TM
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./PatternParser.bend as PP

# Extended openCypher expression parser.
#
# Adds parentheses, list literals, function calls, nested expressions, postfix
# properties, unary operators, and precedence-correct binary expressions.
#
# The grammar is one fuel-bounded recursive function. Continuation modes carry
# recursive results as ordinary fields, avoiding unsupported mutual recursion
# and lambda-pattern matching.

type CypherExprParseValue is Data:
  expr_parse_value{expr: A.CypherExpr}
  list_parse_value{items: List<&2, A.CypherExpr>}
  args_parse_value{items: List<&2, A.CypherExpr>}
  distinct_args_parse_value{items: List<&2, A.CypherExpr>}
  star_parse_value{}
  map_parse_value{items: List<&2, A.CypherMapEntryExpr>}
  pattern_parse_value{pattern: A.CypherPattern}

type CypherListItemStart is Data:
  list_item_pattern{}
  list_item_variable{variable: String}
  list_item_expression{}

def classify_list_item_start(
  pattern: Bool,
  variable: Maybe<&2, String>
) -> CypherListItemStart:
  match pattern variable:
    case True{} _:
      list_item_pattern{}
    case False{} Some{name}:
      list_item_variable{name}
    case False{} None{}:
      list_item_expression{}

type CypherExprMode is Data:
  expr_mode{minimum: U32}
  expr_unary_mode{op: A.CypherUnaryOp, minimum: U32}
  expr_unary_after{result: P.CypherParse<CypherExprParseValue>, op: A.CypherUnaryOp, minimum: U32}
  expr_primary_mode{minimum: U32}
  expr_case_start_mode{minimum: U32}
  expr_case_input_after{result: P.CypherParse<CypherExprParseValue>, minimum: U32}
  expr_case_branches_mode{input: Maybe<&2, A.CypherExpr>, acc: List<&2, A.CypherCaseBranch>, minimum: U32}
  expr_case_when_after{
    result: P.CypherParse<CypherExprParseValue>,
    input: Maybe<&2, A.CypherExpr>,
    acc: List<&2, A.CypherCaseBranch>,
    minimum: U32,
  }
  expr_case_then_mode{
    input: Maybe<&2, A.CypherExpr>,
    acc: List<&2, A.CypherCaseBranch>,
    when: A.CypherExpr,
    minimum: U32,
  }
  expr_case_then_after{
    result: P.CypherParse<CypherExprParseValue>,
    input: Maybe<&2, A.CypherExpr>,
    acc: List<&2, A.CypherCaseBranch>,
    when: A.CypherExpr,
    minimum: U32,
  }
  expr_case_else_after{
    result: P.CypherParse<CypherExprParseValue>,
    input: Maybe<&2, A.CypherExpr>,
    acc: List<&2, A.CypherCaseBranch>,
    minimum: U32,
  }
  expr_case_end_mode{
    input: Maybe<&2, A.CypherExpr>,
    acc: List<&2, A.CypherCaseBranch>,
    fallback: Maybe<&2, A.CypherExpr>,
    minimum: U32,
  }
  expr_list_after_primary{result: P.CypherParse<CypherExprParseValue>, minimum: U32}
  expr_map_after_primary{result: P.CypherParse<CypherExprParseValue>, minimum: U32}
  expr_map_mode{acc: List<&2, A.CypherMapEntryExpr>}
  expr_map_key_after{result: P.CypherParse<String>, acc: List<&2, A.CypherMapEntryExpr>}
  expr_map_value_mode{key: String, acc: List<&2, A.CypherMapEntryExpr>}
  expr_map_value_after{
    result: P.CypherParse<CypherExprParseValue>,
    key: String,
    acc: List<&2, A.CypherMapEntryExpr>,
  }
  expr_map_after_mode{entry: A.CypherMapEntryExpr, acc: List<&2, A.CypherMapEntryExpr>}
  expr_paren_after{result: P.CypherParse<CypherExprParseValue>, minimum: U32}
  expr_paren_close_after{result: P.CypherParse<Unit>, expr: A.CypherExpr, minimum: U32}
  expr_atom_after{result: P.CypherParse<A.CypherExpr>, minimum: U32}
  expr_postfix_mode{expr: A.CypherExpr, minimum: U32}
  expr_index_mode{base: A.CypherExpr, minimum: U32}
  expr_index_after{result: P.CypherParse<CypherExprParseValue>, base: A.CypherExpr, minimum: U32}
  expr_index_after_mode{index: A.CypherExpr, base: A.CypherExpr, minimum: U32}
  expr_slice_end_mode{base: A.CypherExpr, start: Maybe<&2, A.CypherExpr>, minimum: U32}
  expr_slice_end_after{
    result: P.CypherParse<CypherExprParseValue>,
    base: A.CypherExpr,
    start: Maybe<&2, A.CypherExpr>,
    minimum: U32,
  }
  expr_slice_end_after_mode{
    end: A.CypherExpr,
    base: A.CypherExpr,
    start: Maybe<&2, A.CypherExpr>,
    minimum: U32,
  }
  expr_slice_step_mode{
    base: A.CypherExpr,
    start: Maybe<&2, A.CypherExpr>,
    end: Maybe<&2, A.CypherExpr>,
    minimum: U32,
  }
  expr_slice_step_after{
    result: P.CypherParse<CypherExprParseValue>,
    base: A.CypherExpr,
    start: Maybe<&2, A.CypherExpr>,
    end: Maybe<&2, A.CypherExpr>,
    minimum: U32,
  }
  expr_slice_step_close_mode{
    base: A.CypherExpr,
    start: Maybe<&2, A.CypherExpr>,
    end: Maybe<&2, A.CypherExpr>,
    step: A.CypherExpr,
    minimum: U32,
  }
  expr_property_after{result: P.CypherParse<String>, expr: A.CypherExpr, minimum: U32}
  expr_label_after{result: P.CypherParse<String>, expr: A.CypherExpr, minimum: U32}
  expr_args_after{result: P.CypherParse<CypherExprParseValue>, name: String, minimum: U32}
  expr_quantifier_variable_after{
    result: P.CypherParse<String>,
    kind: A.CypherQuantifierKind,
    minimum: U32,
  }
  expr_quantifier_in_mode{variable: String, kind: A.CypherQuantifierKind, minimum: U32}
  expr_quantifier_list_after{
    result: P.CypherParse<CypherExprParseValue>,
    variable: String,
    kind: A.CypherQuantifierKind,
    minimum: U32,
  }
  expr_quantifier_where_mode{variable: String, list: A.CypherExpr, kind: A.CypherQuantifierKind, minimum: U32}
  expr_quantifier_where_after{
    result: P.CypherParse<CypherExprParseValue>,
    variable: String,
    list: A.CypherExpr,
    kind: A.CypherQuantifierKind,
    minimum: U32,
  }
  expr_quantifier_close_mode{
    variable: String,
    list: A.CypherExpr,
    where_expr: A.CypherExpr,
    kind: A.CypherQuantifierKind,
    minimum: U32,
  }
  expr_binary_mode{left: A.CypherExpr, minimum: U32, chain: Bool}
  expr_binary_head_after{head: CypherBinaryHead, left: A.CypherExpr, minimum: U32, chain: Bool}
  expr_binary_right_after{
    result: P.CypherParse<CypherExprParseValue>,
    left: A.CypherExpr,
    minimum: U32,
    operator: A.CypherBinaryOp,
    chain: Bool,
  }
  expr_list_mode{acc: List<&2, A.CypherExpr>}
  expr_list_item_start{
    kind: CypherListItemStart,
    acc: List<&2, A.CypherExpr>,
  }
  expr_extended_pattern_after{result: P.CypherParse<A.CypherPattern>}
  # a pattern, one element at a time (PatternParser's steps; the properties and
  # predicate of each node and relationship are read here)
  expr_pattern_step{result: P.CypherParse<PP.CypherPatternStep>}
  expr_pattern_properties{build: PP.CypherPatternBuild, element: PP.CypherPatternElement}
  expr_pattern_properties_after{
    result: P.CypherParse<CypherExprParseValue>,
    build: PP.CypherPatternBuild,
    element: PP.CypherPatternElement,
  }
  expr_pattern_where{
    build: PP.CypherPatternBuild,
    element: PP.CypherPatternElement,
    properties: Maybe<&2, A.CypherExpr>,
  }
  expr_pattern_where_after{
    result: P.CypherParse<CypherExprParseValue>,
    build: PP.CypherPatternBuild,
    element: PP.CypherPatternElement,
    properties: Maybe<&2, A.CypherExpr>,
  }
  expr_extended_pattern_where_mode{pattern: A.CypherPattern}
  expr_extended_pattern_where_after{
    result: P.CypherParse<CypherExprParseValue>,
    pattern: A.CypherPattern,
  }
  expr_extended_pattern_pipe_mode{
    pattern: A.CypherPattern,
    where_expr: Maybe<&2, A.CypherExpr>,
  }
  expr_extended_pattern_projection_mode{
    pattern: A.CypherPattern,
    where_expr: Maybe<&2, A.CypherExpr>,
  }
  expr_extended_pattern_projection_after{
    result: P.CypherParse<CypherExprParseValue>,
    pattern: A.CypherPattern,
    where_expr: Maybe<&2, A.CypherExpr>,
  }
  expr_extended_pattern_close_mode{
    pattern: A.CypherPattern,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
  }
  expr_comprehension_list_after{result: P.CypherParse<CypherExprParseValue>, variable: String}
  expr_comprehension_where_mode{variable: String, list: A.CypherExpr}
  expr_comprehension_where_after{result: P.CypherParse<CypherExprParseValue>, variable: String, list: A.CypherExpr}
  expr_comprehension_projection_mode{
    variable: String,
    list: A.CypherExpr,
    where_expr: Maybe<&2, A.CypherExpr>,
  }
  expr_comprehension_projection_after{
    result: P.CypherParse<CypherExprParseValue>,
    variable: String,
    list: A.CypherExpr,
    where_expr: Maybe<&2, A.CypherExpr>,
  }
  expr_comprehension_close_mode{
    variable: String,
    list: A.CypherExpr,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
  }
  expr_list_item_after{result: P.CypherParse<CypherExprParseValue>, acc: List<&2, A.CypherExpr>}
  expr_list_after_mode{item: A.CypherExpr, acc: List<&2, A.CypherExpr>}
  expr_args_mode{acc: List<&2, A.CypherExpr>, distinct: Bool}
  expr_count_star_close_mode{}
  expr_args_item_after{result: P.CypherParse<CypherExprParseValue>, acc: List<&2, A.CypherExpr>, distinct: Bool}
  expr_args_after_mode{arg: A.CypherExpr, acc: List<&2, A.CypherExpr>, distinct: Bool}
  # reduce(accumulator = init, variable IN list | body)
  expr_reduce_acc_after{result: P.CypherParse<String>, minimum: U32}
  expr_reduce_eq_mode{accumulator: String, minimum: U32}
  expr_reduce_init_after{result: P.CypherParse<CypherExprParseValue>, accumulator: String, minimum: U32}
  expr_reduce_comma_mode{accumulator: String, init: A.CypherExpr, minimum: U32}
  expr_reduce_var_after{result: P.CypherParse<String>, accumulator: String, init: A.CypherExpr, minimum: U32}
  expr_reduce_in_mode{accumulator: String, init: A.CypherExpr, variable: String, minimum: U32}
  expr_reduce_list_after{
    result: P.CypherParse<CypherExprParseValue>,
    accumulator: String,
    init: A.CypherExpr,
    variable: String,
    minimum: U32,
  }
  expr_reduce_pipe_mode{accumulator: String, init: A.CypherExpr, variable: String, list: A.CypherExpr, minimum: U32}
  expr_reduce_body_after{
    result: P.CypherParse<CypherExprParseValue>,
    accumulator: String,
    init: A.CypherExpr,
    variable: String,
    list: A.CypherExpr,
    minimum: U32,
  }
  expr_reduce_close_mode{
    accumulator: String,
    init: A.CypherExpr,
    variable: String,
    list: A.CypherExpr,
    body: A.CypherExpr,
    minimum: U32,
  }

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

def float_atom_result(
  result: Maybe<&2, FL.F64>,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match result:
    case Some{+value}:
      Bool.pick(
        P.CypherParse<A.CypherExpr>,
        FL.is_inf(value),
        P.parse_error{"FloatingPointOverflow", P.current_offset(state)},
        P.parse_ok{A.expr_literal{A.cypher_float{value}}, P.advance_state(state)}
      )
    case None{}:
      P.parse_error{"invalid float literal", P.current_offset(state)}

def is_temporal_keyword(keyword: T.CypherKeyword) -> Bool:
  match keyword:
    case T.keyword_date{}:
      True{}
    case T.keyword_time{}:
      True{}
    case T.keyword_localtime{}:
      True{}
    case T.keyword_localdatetime{}:
      True{}
    case T.keyword_datetime{}:
      True{}
    case T.keyword_duration{}:
      True{}
    case _:
      False{}

def temporal_keyword_value(
  keyword: T.CypherKeyword,
  +value: String
) -> A.CypherValue:
  match keyword:
    case T.keyword_date{}:
      TM.temporal_literal("date", value)
    case T.keyword_time{}:
      TM.temporal_literal("time", value)
    case T.keyword_localtime{}:
      TM.temporal_literal("localtime", value)
    case T.keyword_localdatetime{}:
      TM.temporal_literal("localdatetime", value)
    case T.keyword_datetime{}:
      TM.temporal_literal("datetime", value)
    case T.keyword_duration{}:
      TM.temporal_literal("duration", value)
    case _:
      A.cypher_null{}

def temporal_keyword_name(keyword: T.CypherKeyword) -> String:
  match keyword:
    case T.keyword_date{}:
      "date"
    case T.keyword_time{}:
      "time"
    case T.keyword_localtime{}:
      "localtime"
    case T.keyword_localdatetime{}:
      "localdatetime"
    case T.keyword_datetime{}:
      "datetime"
    case T.keyword_duration{}:
      "duration"
    case _:
      "date"

def parse_temporal_string_token(
  token: T.CypherToken,
  keyword: T.CypherKeyword,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_string{value}, _, _}:
      P.parse_ok{
        A.expr_literal{temporal_keyword_value(keyword, value)},
        P.advance_state(state),
      }
    case _:
      # not a literal: the keyword is a name (WITH a.date AS date ... ORDER BY date)
      P.parse_ok{A.expr_variable{temporal_keyword_name(keyword)}, state}

def temporal_call_form(
  keyword: T.CypherKeyword,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  P.parse_ok{A.expr_variable{temporal_keyword_name(keyword)}, state}

def parse_temporal_next_token(
  next_token: T.CypherToken,
  keyword: T.CypherKeyword,
  +next_state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match next_token:
    case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
      temporal_call_form(keyword, next_state)
    case T.cypher_token{T.token_symbol{T.symbol_dot{}}, _, _}:
      temporal_call_form(keyword, next_state)
    case _:
      parse_temporal_string_token(next_token, keyword, next_state)

def parse_temporal_keyword(
  keyword: T.CypherKeyword,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  +next_state = P.advance_state(state)
  +next_token = P.peek_token(next_state)
  parse_temporal_next_token(next_token, keyword, next_state)

def extended_token_atom(
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_float{text}, _, _}:
      float_atom_result(FL.read(text), state)
    case T.cypher_token{T.token_keyword{T.keyword_all{}}, _, _}:
      P.parse_ok{A.expr_variable{"all"}, P.advance_state(state)}
    case T.cypher_token{T.token_keyword{+keyword}, _, _}:
      Bool.pick(
        P.CypherParse<A.CypherExpr>,
        is_temporal_keyword(keyword),
        parse_temporal_keyword(keyword, state),
        P.token_atom(token, state)
      )
    case _:
      P.token_atom(token, state)

# NOT applies to a comparison (NOT a = b); a sign binds tighter than any binary
# operator, ^ included (-3 ^ 2 is (-3) ^ 2 = 9.0)
def unary_minimum(op: A.CypherUnaryOp) -> U32:
  match op:
    case A.unary_not{}:
      4
    case _:
      9

# every binary operator is left-associative, ^ included (2 ^ 3 ^ 2 is (2 ^ 3) ^ 2)
def binary_right_minimum(+op: A.CypherBinaryOp) -> U32:
  U32.add(P.binary_precedence(op), 1)

type CypherBinaryHead is Data:
  cypher_binary_head{op: A.CypherBinaryOp, state: P.CypherParseState}

def operator_needs_with(op: A.CypherBinaryOp) -> Bool:
  match op:
    case A.binary_starts_with{}:
      True{}
    case A.binary_ends_with{}:
      True{}
    case _:
      False{}

def skip_with_state(
  op: A.CypherBinaryOp,
  +state: P.CypherParseState
) -> P.CypherParseState:
  Bool.pick(
    P.CypherParseState,
    operator_needs_with(op),
    Bool.pick(
      P.CypherParseState,
      P.token_has_keyword(P.peek_token(state), T.keyword_with{}),
      P.advance_state(state),
      state
    ),
    state
  )

def binary_head_token(
  token: T.CypherToken,
  +op: A.CypherBinaryOp,
  +state: P.CypherParseState
) -> CypherBinaryHead:
  match token op:
    case T.cypher_token{T.token_keyword{T.keyword_not{}}, _, _} A.binary_is_null{}:
      cypher_binary_head{A.binary_is_not_null{}, P.advance_state(state)}
    case _ _:
      cypher_binary_head{op, skip_with_state(op, state)}

def binary_head(
  op: A.CypherBinaryOp,
  +state: P.CypherParseState
) -> CypherBinaryHead:
  binary_head_token(P.peek_token(state), op, state)

def comprehension_variable(
  token: T.CypherToken,
  next_token: T.CypherToken
) -> Maybe<&2, String>:
  match token next_token:
    case T.cypher_token{T.token_identifier{value}, _, _} T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
      Some{value}
    case T.cypher_token{T.token_backtick_identifier{value}, _, _} T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
      Some{value}
    case T.cypher_token{T.token_keyword{_}, text, _} T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
      Some{text}
    case _ _:
      None{}

def is_reduce_name(+name: String) -> Bool:
  String.eq(String.to_lower(name), "reduce")

def is_quantifier_name(+name: String) -> Bool:
  +lower = String.to_lower(name)
  Bool.or(
    Bool.or(String.eq(lower, "none"), String.eq(lower, "single")),
    Bool.or(String.eq(lower, "all"), String.eq(lower, "any"))
  )

def quantifier_kind_lower(lower: String) -> A.CypherQuantifierKind:
  match lower:
    case "none":
      A.quantifier_none{}
    case "single":
      A.quantifier_single{}
    case "all":
      A.quantifier_all{}
    case _:
      A.quantifier_any{}

def quantifier_kind(name: String) -> A.CypherQuantifierKind:
  quantifier_kind_lower(String.to_lower(name))

def maybe_fold_value(
  A: Data,
  B: Data,
  value: Maybe<&2, A>,
  none: B,
  some: A -> B
) -> B:
  match value:
    case None{}:
      none
    case Some{item}:
      some(item)

def after_matching_paren_go(
  tokens: List<&2, T.CypherToken>,
  depth: Nat
) -> Maybe<&2, List<&2, T.CypherToken>>:
  match tokens:
    case Nil{}:
      None{}
    case token <> rest:
      match token:
        case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
          after_matching_paren_go(rest, Nat.add(depth, 1n))
        case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
          match depth:
            case 1n:
              Some{rest}
            case _:
              after_matching_paren_go(rest, Nat.sub(depth, 1n))
        case _:
          after_matching_paren_go(rest, depth)

def pattern_continuation(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_minus{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_dash_dash{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_comma{}}, _, _}:
      True{}
    case _:
      False{}

def pattern_after_paren(
  tokens: Maybe<&2, List<&2, T.CypherToken>>
) -> Bool:
  match tokens:
    case Some{rest}:
      match rest:
        case token <> _:
          pattern_continuation(token)
        case Nil{}:
          False{}
    case None{}:
      False{}

# The inside of a node pattern: [name] {:label} [{...} | $param | WHERE ...] ')'. A
# parenthesized expression like (4 ^ 3) - 1 is not one, so it stays arithmetic.
def node_pattern_close(tokens: List<&2, T.CypherToken>) -> Bool:
  match tokens:
    case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _} <> _:
      True{}
    case T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _} <> _:
      True{}
    case T.cypher_token{T.token_parameter{_}, _, _} <> _:
      True{}
    # (n:L WHERE ...): a node pattern's own predicate
    case T.cypher_token{T.token_keyword{T.keyword_where{}}, _, _} <> _:
      True{}
    case _:
      False{}

def node_pattern_labels(+tokens: List<&2, T.CypherToken>) -> Bool:
  match tokens:
    case T.cypher_token{T.token_symbol{T.symbol_colon{}}, _, _} <> rest:
      match rest:
        case _ <> after_label:
          node_pattern_labels(after_label)
        case Nil{}:
          False{}
    case _:
      node_pattern_close(tokens)

def node_pattern_inner(+tokens: List<&2, T.CypherToken>) -> Bool:
  match tokens:
    case T.cypher_token{T.token_identifier{_}, _, _} <> rest:
      node_pattern_labels(rest)
    case T.cypher_token{T.token_backtick_identifier{_}, _, _} <> rest:
      node_pattern_labels(rest)
    case T.cypher_token{T.token_keyword{_}, _, _} <> rest:
      node_pattern_labels(rest)
    case _:
      node_pattern_labels(tokens)

def pattern_expression_tokens(tokens: List<&2, T.CypherToken>) -> Bool:
  match tokens:
    case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _} <> +rest:
      Bool.and(node_pattern_inner(rest), pattern_after_paren(after_matching_paren_go(rest, 1n)))
    case _:
      False{}

# --- Map projection: var{.key, key: expr, x, .*} -------------------------------
# Rewritten, token by token, into a map literal the expression parser already
# reads: .key -> key: var.key, x -> x: x, .* -> `$star`: true (a key no query
# can write). The literal becomes $mapProjection(var, literal), which adds the
# entity's or map's own entries when `$star` is there.

def mp_sym(symbol: T.CypherSymbol, offset: U32) -> T.CypherToken:
  T.cypher_token{T.token_symbol{symbol}, "", offset}

def mp_kind_is(+token: T.CypherToken, +which: U32) -> Bool:
  # 0 opener ({ [ (), 1 closer (} ] )), 2 comma, 3 dot, 4 star, 5 lbrace, 6 identifier
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _}:
      Bool.or(U32.is_eq(which, 0), U32.is_eq(which, 5))
    case T.cypher_token{T.token_symbol{T.symbol_lbracket{}}, _, _}:
      U32.is_eq(which, 0)
    case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
      U32.is_eq(which, 0)
    case T.cypher_token{T.token_symbol{T.symbol_rbrace{}}, _, _}:
      U32.is_eq(which, 1)
    case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
      U32.is_eq(which, 1)
    case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
      U32.is_eq(which, 1)
    case T.cypher_token{T.token_symbol{T.symbol_comma{}}, _, _}:
      U32.is_eq(which, 2)
    case T.cypher_token{T.token_symbol{T.symbol_dot{}}, _, _}:
      U32.is_eq(which, 3)
    case T.cypher_token{T.token_symbol{T.symbol_star{}}, _, _}:
      U32.is_eq(which, 4)
    case T.cypher_token{T.token_identifier{_}, _, _}:
      U32.is_eq(which, 6)
    case T.cypher_token{T.token_backtick_identifier{_}, _, _}:
      U32.is_eq(which, 6)
    case _:
      False{}

def mp_token_offset(token: T.CypherToken) -> U32:
  match token:
    case T.cypher_token{_, _, offset}:
      offset

def mp_head_is(tokens: List<&2, T.CypherToken>, which: U32) -> Bool:
  match tokens:
    case Nil{}:
      False{}
    case token <> _:
      mp_kind_is(token, which)

def mp_item_end(+tokens: List<&2, T.CypherToken>) -> Bool:
  Bool.or(mp_head_is(tokens, 2), mp_head_is(tokens, 1))

type CypherMapProjStep is Data:
  mp_step{
    emit: List<&2, T.CypherToken>,
    rest: List<&2, T.CypherToken>,
    depth: Nat,
    item_start: Bool,
    done: Bool,
  }

def mp_is_one(depth: Nat) -> Bool:
  match depth:
    case 1n:
      True{}
    case _:
      False{}

def mp_is_zero(depth: Nat) -> Bool:
  match depth:
    case 0n:
      True{}
    case _:
      False{}

# one token outside an item rewrite: bracket depth, item starts, the end
def mp_plain(+token: T.CypherToken, +rest: List<&2, T.CypherToken>, +depth: Nat) -> CypherMapProjStep:
  Bool.pick(
    CypherMapProjStep,
    mp_kind_is(token, 0),
    mp_step{[token], rest, Nat.add(depth, 1n), Bool.and(mp_is_zero(depth), mp_kind_is(token, 5)), False{}},
    Bool.pick(
      CypherMapProjStep,
      mp_kind_is(token, 1),
      mp_step{[token], rest, Nat.sub(depth, 1n), False{}, mp_is_one(depth)},
      mp_step{[token], rest, depth, Bool.and(mp_kind_is(token, 2), mp_is_one(depth)), False{}}
    )
  )

def mp_dot_item(+var: String, +dot: T.CypherToken, +rest: List<&2, T.CypherToken>, +depth: Nat) -> CypherMapProjStep:
  match rest:
    case +name <> after:
      Bool.pick(
        CypherMapProjStep,
        mp_kind_is(name, 4),
        mp_step{[T.cypher_token{T.token_backtick_identifier{"$star"}, "`$star`", mp_token_offset(dot)}, mp_sym(T.symbol_colon{}, mp_token_offset(dot)), T.cypher_token{T.token_keyword{T.keyword_true{}}, "true", mp_token_offset(dot)}], after, depth, False{}, False{}},
        mp_step{[name, mp_sym(T.symbol_colon{}, mp_token_offset(dot)), T.cypher_token{T.token_identifier{var}, var, mp_token_offset(dot)}, dot, name], after, depth, False{}, False{}}
      )
    case Nil{}:
      mp_plain(dot, rest, depth)

def mp_rewrite_step(
  +var: String,
  +token: T.CypherToken,
  +rest: List<&2, T.CypherToken>,
  +depth: Nat,
  +item_start: Bool
) -> CypherMapProjStep:
  Bool.pick(
    CypherMapProjStep,
    Bool.and(item_start, mp_is_one(depth)),
    Bool.pick(
      CypherMapProjStep,
      mp_kind_is(token, 3),
      mp_dot_item(var, token, rest, depth),
      Bool.pick(
        CypherMapProjStep,
        Bool.and(mp_kind_is(token, 6), mp_item_end(rest)),
        mp_step{[token, mp_sym(T.symbol_colon{}, mp_token_offset(token)), token], rest, depth, False{}, False{}},
        mp_plain(token, rest, depth)
      )
    ),
    mp_plain(token, rest, depth)
  )

def mp_rewrite_go(
  +fuel: Nat,
  +var: String,
  step: CypherMapProjStep,
  +acc: List<&2, T.CypherToken>
) -> List<&2, T.CypherToken>:
  match fuel:
    case 0n:
      List.reverse(&2, T.CypherToken, acc)
    case 1n+next_fuel:
      match step:
        case mp_step{emit, rest, +depth, item_start, done}:
          match rest:
            case Nil{}:
              List.reverse(&2, T.CypherToken, List.reverse.go(&2, T.CypherToken, emit, acc))
            case +token <> +after:
              match done:
                case True{}:
                  List.reverse.go(&2, T.CypherToken, List.reverse.go(&2, T.CypherToken, emit, acc), token <> after)
                case False{}:
                  mp_rewrite_go(next_fuel, var, mp_rewrite_step(var, token, after, depth, item_start), List.reverse.go(&2, T.CypherToken, emit, acc))

# the tokens from '{' on, with the projection's items rewritten
def mp_rewrite(+var: String, tokens: List<&2, T.CypherToken>) -> List<&2, T.CypherToken>:
  mp_rewrite_go(1073741824n, var, mp_step{Nil{}, tokens, 0n, False{}, False{}}, Nil{})

def mp_state(+var: String, +state: P.CypherParseState) -> P.CypherParseState:
  match state:
    case P.cypher_parse_state{tokens, index, fallback}:
      P.cypher_parse_state{mp_rewrite(var, tokens), index, fallback}

# --- EXISTS { subquery } ------------------------------------------------------
# The expression parser cannot parse clauses (QueryParser imports it), so it
# keeps the tokens between the braces; QueryEval parses and runs them.

type CypherBraced is Data:
  cypher_braced{inner: List<&2, T.CypherToken>, consumed: Nat}

def exists_brace_start(state: P.CypherParseState) -> Bool:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      match tokens:
        case T.cypher_token{T.token_keyword{T.keyword_exists{}}, _, _} <> T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _} <> _:
          True{}
        case _:
          False{}

# the tokens up to the '}' that closes depth 1, and how many tokens that took
def capture_braced(
  tokens: List<&2, T.CypherToken>,
  depth: Nat,
  +acc: List<&2, T.CypherToken>,
  +count: Nat
) -> Maybe<&2, CypherBraced>:
  match tokens:
    case Nil{}:
      None{}
    case +token <> rest:
      match token:
        case T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _}:
          capture_braced(rest, Nat.add(depth, 1n), token <> acc, Nat.add(count, 1n))
        case T.cypher_token{T.token_symbol{T.symbol_rbrace{}}, _, _}:
          match depth:
            case 1n:
              Some{cypher_braced{List.reverse(&2, T.CypherToken, acc), Nat.add(count, 1n)}}
            case _:
              capture_braced(rest, Nat.sub(depth, 1n), token <> acc, Nat.add(count, 1n))
        case _:
          capture_braced(rest, depth, token <> acc, Nat.add(count, 1n))

# a subquery may only read (an update inside EXISTS is InvalidClauseComposition)
def token_is_update(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_create{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_delete{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_detach{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_merge{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_remove{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
      True{}
    case _:
      False{}

def tokens_have_update(tokens: List<&2, T.CypherToken>) -> Bool:
  match tokens:
    case Nil{}:
      False{}
    case token <> rest:
      Bool.or(token_is_update(token), tokens_have_update(rest))

def advance_n(n: Nat, +state: P.CypherParseState) -> P.CypherParseState:
  match n:
    case 0n:
      state
    case 1n+rest:
      advance_n(rest, P.advance_state(state))

def parse_exists_subquery.result(
  captured: Maybe<&2, CypherBraced>,
  +after_open: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match captured:
    case None{}:
      P.parse_error{"expected '}'", P.current_offset(after_open)}
    case Some{cypher_braced{+inner, consumed}}:
      Bool.pick(
        P.CypherParse<A.CypherExpr>,
        tokens_have_update(inner),
        P.parse_error{"InvalidClauseComposition: an EXISTS subquery cannot update", P.current_offset(after_open)},
        P.parse_ok{A.expr_exists_subquery{inner}, advance_n(consumed, after_open)}
      )

def parse_exists_subquery.go(+after_open: P.CypherParseState) -> P.CypherParse<A.CypherExpr>:
  match after_open:
    case P.cypher_parse_state{tokens, _, _}:
      parse_exists_subquery.result(capture_braced(tokens, 1n, Nil{}, 0n), after_open)

# state is at EXISTS, followed by '{'
def parse_exists_subquery(+state: P.CypherParseState) -> P.CypherParse<A.CypherExpr>:
  parse_exists_subquery.go(P.advance_state(P.advance_state(state)))

# COUNT { ... }: like EXISTS { ... }, the number of rows instead
def count_brace_start(state: P.CypherParseState) -> Bool:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      match tokens:
        case T.cypher_token{T.token_identifier{name}, _, _} <> T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _} <> _:
          String.eq(String.to_lower(name), "count")
        case _:
          False{}

def parse_count_subquery.result(
  captured: Maybe<&2, CypherBraced>,
  +after_open: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match captured:
    case None{}:
      P.parse_error{"expected '}'", P.current_offset(after_open)}
    case Some{cypher_braced{+inner, consumed}}:
      Bool.pick(
        P.CypherParse<A.CypherExpr>,
        tokens_have_update(inner),
        P.parse_error{"InvalidClauseComposition: a COUNT subquery cannot update", P.current_offset(after_open)},
        P.parse_ok{A.expr_count_subquery{inner}, advance_n(consumed, after_open)}
      )

def parse_count_subquery.go(+after_open: P.CypherParseState) -> P.CypherParse<A.CypherExpr>:
  match after_open:
    case P.cypher_parse_state{tokens, _, _}:
      parse_count_subquery.result(capture_braced(tokens, 1n, Nil{}, 0n), after_open)

# state is at COUNT, followed by '{'
def parse_count_subquery(+state: P.CypherParseState) -> P.CypherParse<A.CypherExpr>:
  parse_count_subquery.go(P.advance_state(P.advance_state(state)))

def pattern_expression_start(state: P.CypherParseState) -> Bool:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      pattern_expression_tokens(tokens)

# name = (pattern ...: a named path, as in [p = (n)-->() | p]
def named_pattern_tokens(tokens: List<&2, T.CypherToken>) -> Bool:
  match tokens:
    case T.cypher_token{T.token_identifier{_}, _, _} <> T.cypher_token{T.token_symbol{T.symbol_eq{}}, _, _} <> rest:
      pattern_expression_tokens(rest)
    case _:
      False{}

def named_pattern_start(state: P.CypherParseState) -> Bool:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      named_pattern_tokens(tokens)

def expr_value(
  result: P.CypherParse<CypherExprParseValue>
) -> P.CypherParse<A.CypherExpr>:
  match result:
    case P.parse_ok{expr_parse_value{expr}, state}:
      P.parse_ok{expr, state}
    case P.parse_error{message, offset}:
      P.parse_error{message, offset}
    case _:
      P.parse_error{"internal expression parser error", 0}

def pattern_value(
  result: P.CypherParse<CypherExprParseValue>
) -> P.CypherParse<A.CypherPattern>:
  match result:
    case P.parse_ok{pattern_parse_value{pattern}, state}:
      P.parse_ok{pattern, state}
    case P.parse_error{message, offset}:
      P.parse_error{message, offset}
    case _:
      P.parse_error{"internal pattern parser error", 0}

# --- Unified recursive parser ------------------------------------------------

# n:A:B tests both labels on n: n:A AND n:B
def label_chain_base(e: A.CypherExpr) -> Maybe<&2, A.CypherExpr>:
  match e:
    case A.expr_label_test{base, _}:
      Some{base}
    case A.expr_binary{A.binary_and{}, _, right}:
      label_chain_base(right)
    case _:
      None{}

def add_label_test.go(chain: Maybe<&2, A.CypherExpr>, +expr: A.CypherExpr, +label: String) -> A.CypherExpr:
  match chain:
    case Some{base}:
      A.expr_binary{A.binary_and{}, expr, A.expr_label_test{base, label}}
    case None{}:
      A.expr_label_test{expr, label}

def add_label_test(+expr: A.CypherExpr, +label: String) -> A.CypherExpr:
  add_label_test.go(label_chain_base(expr), expr, label)

def is_comparison_op(op: A.CypherBinaryOp) -> Bool:
  match op:
    case A.binary_eq{}:
      True{}
    case A.binary_neq{}:
      True{}
    case A.binary_lt{}:
      True{}
    case A.binary_le{}:
      True{}
    case A.binary_gt{}:
      True{}
    case A.binary_ge{}:
      True{}
    case _:
      False{}

# the right operand of the last comparison of a chain (a < b AND b < c: c)
def last_comparison_rhs(e: A.CypherExpr) -> A.CypherExpr:
  match e:
    case A.expr_binary{A.binary_and{}, _, right}:
      last_comparison_rhs(right)
    case A.expr_binary{_, _, right}:
      right
    case _:
      e

def parse_expr_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  mode: CypherExprMode,
  +token: T.CypherToken,
  +op: Maybe<&2, A.CypherBinaryOp>,
  +accepted: Bool
) -> P.CypherParse<CypherExprParseValue>:
  match fuel:
    case 0n:
      P.parse_error{"expression fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match mode:
        case expr_mode{+minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_not{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_unary_mode{A.unary_not{}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case T.cypher_token{T.token_symbol{T.symbol_plus{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_unary_mode{A.unary_plus{}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case T.cypher_token{T.token_symbol{T.symbol_minus{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              # the pick chooses the next mode (data): one parse of the rest
              # (expr_atom_after continues from its result's own state)
              parse_expr_go(
                next_fuel,
                next_state,
                Bool.pick(
                  CypherExprMode,
                  P.negative_integer_requires_literal(next_token),
                  expr_atom_after{
                    maybe_fold_value(
                      A.CypherValue,
                      P.CypherParse<A.CypherExpr>,
                      P.negative_integer_value(next_token),
                      P.parse_error{"invalid integer literal", P.token_offset(next_token)},
                      number => P.parse_ok{A.expr_literal{number}, P.advance_state(next_state)}
                    ),
                    minimum,
                  },
                  expr_unary_mode{A.unary_minus{}, minimum}
                ),
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_primary_mode{minimum},
                token,
                op,
                accepted
              )

        case expr_unary_mode{+operator, +minimum}:
          parse_expr_go(
            next_fuel,
            state,
            expr_unary_after{
              parse_expr_go(
                next_fuel,
                state,
                expr_mode{unary_minimum(operator)},
                token,
                op,
                accepted
              ),
              operator,
              minimum,
            },
            token,
            op,
            accepted
          )

        case expr_unary_after{result, operator, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{arg}, +next_state}:
              # -x is an operand: the operators after it apply to it (-1 * 2)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_binary_mode{A.expr_unary{operator, arg}, minimum, False{}},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal unary parser error", P.current_offset(state)}

        case expr_primary_mode{+minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_exists{}}, _, _}:
              parse_expr_go(
                next_fuel,
                state,
                Bool.pick(
                  CypherExprMode,
                  exists_brace_start(state),
                  expr_atom_after{parse_exists_subquery(state), minimum},
                  expr_atom_after{PP.exists_end(pattern_value(parse_expr_go(next_fuel, state, expr_pattern_step{PP.exists_begin(state)}, token, op, accepted))), minimum}
                ),
                token,
                op,
                accepted
              )
            case T.cypher_token{T.token_keyword{T.keyword_case{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_start_mode{minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case T.cypher_token{T.token_symbol{T.symbol_lbracket{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_list_after_primary{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_list_mode{Nil{}},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_map_after_primary{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_map_mode{Nil{}},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                Bool.pick(
                  CypherExprMode,
                  pattern_expression_start(state),
                  expr_atom_after{
                    P.parse_map(
                      A.CypherPattern,
                      A.CypherExpr,
                      pattern_value(parse_expr_go(next_fuel, state, expr_pattern_step{PP.pattern_begin(state, False{})}, token, op, accepted)),
                      pattern => A.expr_pattern{pattern}
                    ),
                    minimum,
                  },
                  expr_paren_after{
                    parse_expr_go(
                      next_fuel,
                      next_state,
                      expr_mode{1},
                      next_token,
                      next_op,
                      P.binary_accepted(next_op, 1)
                    ),
                    minimum,
                  }
                ),
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              parse_expr_go(
                next_fuel,
                state,
                Bool.pick(
                  CypherExprMode,
                  count_brace_start(state),
                  expr_atom_after{parse_count_subquery(state), minimum},
                  expr_atom_after{extended_token_atom(token, state), minimum}
                ),
                token,
                op,
                accepted
              )

        case expr_case_start_mode{+minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_when{}}, _, _}:
              parse_expr_go(
                next_fuel,
                state,
                expr_case_branches_mode{None{}, Nil{}, minimum},
                token,
                op,
                accepted
              )
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_case_input_after{
                  parse_expr_go(
                    next_fuel,
                    state,
                    expr_mode{1},
                    token,
                    op,
                    P.binary_accepted(op, 1)
                  ),
                  minimum,
                },
                token,
                op,
                P.binary_accepted(op, 1)
              )

        case expr_case_input_after{result, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{input}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_branches_mode{Some{input}, Nil{}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal CASE input parser error", P.current_offset(state)}

        case expr_case_branches_mode{+input, +acc, +minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_when{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_when_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  input,
                  acc,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_keyword{T.keyword_else{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_else_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  input,
                  acc,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_keyword{T.keyword_end{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{
                  A.expr_case{
                    input,
                    List.reverse(&2, A.CypherCaseBranch, acc),
                    None{},
                  },
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              P.parse_error{"expected WHEN, ELSE, or END", P.current_offset(state)}

        case expr_case_when_after{result, +input, +acc, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{when}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_then_mode{input, acc, when, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal CASE WHEN parser error", P.current_offset(state)}

        case expr_case_then_mode{+input, +acc, when, +minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_then{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_then_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  input,
                  acc,
                  when,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected THEN", P.current_offset(state)}

        case expr_case_then_after{result, +input, +acc, when, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{then}, +next_state}:
              +branch : A.CypherCaseBranch = A.cypher_case_branch{input, when, then}
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_branches_mode{input, branch <> acc, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal CASE THEN parser error", P.current_offset(state)}

        case expr_case_else_after{result, +input, +acc, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{fallback}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_case_end_mode{
                  input,
                  List.reverse(&2, A.CypherCaseBranch, acc),
                  Some{fallback},
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal CASE ELSE parser error", P.current_offset(state)}

        case expr_case_end_mode{+input, acc, fallback, +minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_end{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_case{input, acc, fallback}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              P.parse_error{"expected END", P.current_offset(state)}

        case expr_list_after_primary{result, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{expr}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{expr, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_ok{list_parse_value{items}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_list{items}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal list literal parser error", P.current_offset(state)}

        case expr_map_after_primary{result, +minimum}:
          match result:
            case P.parse_ok{map_parse_value{items}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_map{items}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal map literal parser error", P.current_offset(state)}

        case expr_map_mode{acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbrace{}}, _, _}:
              P.parse_ok{
                map_parse_value{List.reverse(&2, A.CypherMapEntryExpr, acc)},
                P.advance_state(state),
              }
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_map_key_after{P.parse_schema_name(state), acc},
                token,
                op,
                accepted
              )

        case expr_map_key_after{result, acc}:
          match result:
            case P.parse_ok{key, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_map_value_mode{key, acc},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal map key parser error", P.current_offset(state)}

        case expr_map_value_mode{key, acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_colon{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_map_value_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  key,
                  acc,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected ':' after map key", P.current_offset(state)}

        case expr_map_value_after{result, key, acc}:
          match result:
            case P.parse_ok{expr_parse_value{value}, +next_state}:
              +entry : A.CypherMapEntryExpr = A.cypher_map_entry_expr{key, value}
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_map_after_mode{entry, acc},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal map value parser error", P.current_offset(state)}

        case expr_map_after_mode{entry, acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_comma{}}, _, _}:
              # a key must follow: no trailing comma ({a: 1,})
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_map_key_after{P.parse_schema_name(next_state), entry <> acc},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_rbrace{}}, _, _}:
              P.parse_ok{
                map_parse_value{List.reverse(&2, A.CypherMapEntryExpr, entry <> acc)},
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected ',' or '}'", P.current_offset(state)}

        case expr_paren_after{result, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{expr}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_paren_close_after{
                  P.expect_symbol(next_state, T.symbol_rparen{}),
                  expr,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal parenthesized parser error", P.current_offset(state)}

        case expr_paren_close_after{result, expr, +minimum}:
          match result:
            case P.parse_ok{Unit{}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{expr, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal closing parenthesis parser error", P.current_offset(state)}

        case expr_atom_after{result, +minimum}:
          match result:
            case P.parse_ok{expr, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{expr, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal atom parser error", P.current_offset(state)}

        case expr_postfix_mode{+expr, +minimum}:
          match expr token:
            case A.expr_variable{+name} T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _}:
              +rstate = mp_state(name, state)
              +rtoken = P.peek_token(rstate)
              +rop = P.binary_op_from_token(rtoken)
              parse_expr_go(
                next_fuel,
                state,
                expr_atom_after{
                  P.parse_map(
                    A.CypherExpr,
                    A.CypherExpr,
                    expr_value(parse_expr_go(next_fuel, rstate, expr_mode{9}, rtoken, rop, P.binary_accepted(rop, 9))),
                    literal => A.expr_function{"$mapProjection", [A.expr_variable{name}, literal], False{}}
                  ),
                  minimum,
                },
                token,
                op,
                accepted
              )
            case A.expr_variable{+name} T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                Bool.pick(
                  CypherExprMode,
                  is_reduce_name(name),
                  expr_reduce_acc_after{P.parse_identifier(next_state), minimum},
                  Bool.pick(
                    CypherExprMode,
                    is_quantifier_name(name),
                    expr_quantifier_variable_after{
                      P.parse_identifier(next_state),
                      quantifier_kind(name),
                      minimum,
                    },
                    expr_args_after{
                      parse_expr_go(
                        next_fuel,
                        next_state,
                        expr_args_mode{Nil{}, False{}},
                        next_token,
                        next_op,
                        P.binary_accepted(next_op, 1)
                      ),
                      name,
                      minimum,
                    }
                  )
                ),
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case A.expr_property{A.expr_variable{+ns}, +key} T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_args_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_args_mode{Nil{}, False{}},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  String.append(ns, String.append(".", key)),
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _ T.cypher_token{T.token_symbol{T.symbol_lbracket{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_index_mode{expr, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _ T.cypher_token{T.token_symbol{T.symbol_dot{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_property_after{
                  P.parse_schema_name(next_state),
                  expr,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _ T.cypher_token{T.token_symbol{T.symbol_colon{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_label_after{
                  P.parse_schema_name(next_state),
                  expr,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _ _:
              parse_expr_go(
                next_fuel,
                state,
                expr_binary_mode{expr, minimum, False{}},
                token,
                op,
                P.binary_accepted(op, minimum)
              )

        case expr_index_mode{+base, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_slice_end_mode{base, None{}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              P.parse_error{"empty subscript", P.current_offset(state)}
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_index_after{
                  parse_expr_go(
                    next_fuel,
                    state,
                    expr_mode{1},
                    token,
                    op,
                    P.binary_accepted(op, 1)
                  ),
                  base,
                  minimum,
                },
                token,
                op,
                P.binary_accepted(op, 1)
              )

        case expr_index_after{result, +base, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{index}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_index_after_mode{index, base, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal index parser error", P.current_offset(state)}

        case expr_index_after_mode{index, +base, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_index{base, index}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_slice_end_mode{base, Some{index}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected ']' or '..'", P.current_offset(state)}

        case expr_slice_end_mode{+base, +start, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_slice{base, start, None{}, None{}}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_slice_step_mode{base, start, None{}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_slice_end_after{
                  parse_expr_go(
                    next_fuel,
                    state,
                    expr_mode{1},
                    token,
                    op,
                    P.binary_accepted(op, 1)
                  ),
                  base,
                  start,
                  minimum,
                },
                token,
                op,
                P.binary_accepted(op, 1)
              )

        case expr_slice_end_after{result, +base, +start, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{end}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_slice_end_after_mode{end, base, start, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal slice parser error", P.current_offset(state)}

        case expr_slice_end_after_mode{end, +base, +start, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_slice_step_mode{base, start, Some{end}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_slice{base, start, Some{end}, None{}}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              P.parse_error{"expected ']' or '..'", P.current_offset(state)}

        case expr_slice_step_mode{+base, +start, +end, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_slice{base, start, end, None{}}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_slice_step_after{
                  parse_expr_go(
                    next_fuel,
                    state,
                    expr_mode{1},
                    token,
                    op,
                    P.binary_accepted(op, 1)
                  ),
                  base,
                  start,
                  end,
                  minimum,
                },
                token,
                op,
                P.binary_accepted(op, 1)
              )

        case expr_slice_step_after{result, +base, +start, +end, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{step}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_slice_step_close_mode{base, start, end, step, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal slice step parser error", P.current_offset(state)}

        case expr_slice_step_close_mode{+base, +start, +end, step, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_slice{base, start, end, Some{step}}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              P.parse_error{"expected ']'", P.current_offset(state)}

        case expr_property_after{result, expr, +minimum}:
          match result:
            case P.parse_ok{name, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_property{expr, name}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal property parser error", P.current_offset(state)}

        case expr_label_after{result, expr, +minimum}:
          match result:
            case P.parse_ok{label, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{add_label_test(expr, label), minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal label parser error", P.current_offset(state)}

        case expr_quantifier_variable_after{result, +kind, +minimum}:
          match result:
            case P.parse_ok{variable, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_quantifier_in_mode{variable, kind, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal quantifier variable parser error", P.current_offset(state)}

        case expr_quantifier_in_mode{+variable, +kind, +minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_quantifier_list_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  variable,
                  kind,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected IN in quantifier", P.current_offset(state)}

        case expr_quantifier_list_after{result, +variable, +kind, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{list}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_quantifier_where_mode{variable, list, kind, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal quantifier list parser error", P.current_offset(state)}

        case expr_quantifier_where_mode{+variable, +list, +kind, +minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_where{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_quantifier_where_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  variable,
                  list,
                  kind,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected WHERE in quantifier", P.current_offset(state)}

        case expr_quantifier_where_after{result, +variable, +list, +kind, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{where_expr}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_quantifier_close_mode{variable, list, where_expr, kind, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal quantifier predicate parser error", P.current_offset(state)}

        case expr_quantifier_close_mode{+variable, +list, where_expr, +kind, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{
                  A.expr_quantifier{kind, variable, list, where_expr},
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              P.parse_error{"expected ')' after quantifier", P.current_offset(state)}

        case expr_args_after{result, +name, +minimum}:
          match result:
            case P.parse_ok{args_parse_value{args}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_function{name, args, False{}}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_ok{distinct_args_parse_value{args}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_function{name, args, True{}}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_ok{star_parse_value{}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              Bool.pick(
                P.CypherParse<CypherExprParseValue>,
                String.eq(String.to_lower(name), "count"),
                parse_expr_go(
                  next_fuel,
                  next_state,
                  expr_postfix_mode{A.expr_count_star{}, minimum},
                  next_token,
                  next_op,
                  P.binary_accepted(next_op, minimum)
                ),
                P.parse_error{"only count(*) accepts '*'", P.current_offset(next_state)}
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal function call parser error", P.current_offset(state)}

        case expr_binary_mode{left, minimum, chain}:
          match op accepted:
            case None{} _:
              P.parse_ok{expr_parse_value{left}, state}
            case Some{_} False{}:
              P.parse_ok{expr_parse_value{left}, state}
            case Some{operator} True{}:
              parse_expr_go(
                next_fuel,
                state,
                expr_binary_head_after{
                  binary_head(operator, P.advance_state(state)),
                  left,
                  minimum,
                  chain,
                },
                token,
                op,
                accepted
              )

        case expr_binary_head_after{head, left, minimum, chain}:
          match head:
            case cypher_binary_head{+operator, +next_state}:
              +right_minimum = binary_right_minimum(operator)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_binary_right_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{right_minimum},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, right_minimum)
                  ),
                  left,
                  minimum,
                  operator,
                  chain,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, right_minimum)
              )

        case expr_binary_right_after{result, +left, +minimum, +operator, chain}:
          match result:
            case P.parse_ok{expr_parse_value{+right}, +next_state}:
              # a < b < c is a < b AND b < c (comparisons chain; a parenthesized
              # comparison arrives as an atom, its chain flag False)
              +combined : A.CypherExpr = Bool.pick(
                A.CypherExpr,
                Bool.and(chain, is_comparison_op(operator)),
                A.expr_binary{A.binary_and{}, left, A.expr_binary{operator, last_comparison_rhs(left), right}},
                A.expr_binary{operator, left, right}
              )
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_binary_mode{combined, minimum, is_comparison_op(operator)},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal binary parser error", P.current_offset(state)}

        case expr_list_mode{acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              P.parse_ok{
                list_parse_value{List.reverse(&2, A.CypherExpr, acc)},
                P.advance_state(state),
              }
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_list_item_start{
                  classify_list_item_start(
                    Bool.or(pattern_expression_start(state), named_pattern_start(state)),
                    comprehension_variable(token, peek_next_token(state))
                  ),
                  acc,
                },
                token,
                op,
                accepted
              )

        case expr_list_item_start{kind, acc}:
          match kind:
            case list_item_pattern{}:
              parse_expr_go(
                next_fuel,
                state,
                expr_extended_pattern_after{pattern_value(parse_expr_go(next_fuel, state, expr_pattern_step{PP.pattern_begin(state, False{})}, token, op, accepted))},
                token,
                op,
                accepted
              )
            case list_item_variable{name}:
              +after_variable = P.advance_state(state)
              +after_in = P.advance_state(after_variable)
              +next_token = P.peek_token(after_in)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                after_in,
                expr_comprehension_list_after{
                  parse_expr_go(
                    next_fuel,
                    after_in,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  name,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case list_item_expression{}:
              parse_expr_go(
                next_fuel,
                state,
                expr_list_item_after{
                  parse_expr_go(
                    next_fuel,
                    state,
                    expr_mode{1},
                    token,
                    op,
                    accepted
                  ),
                  acc,
                },
                token,
                op,
                accepted
              )

        case expr_pattern_step{result}:
          match result:
            case P.parse_ok{PP.step_element{build, element}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_pattern_properties{build, element},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_ok{PP.step_done{pattern}, next_state}:
              P.parse_ok{pattern_parse_value{pattern}, next_state}
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case expr_pattern_properties{build, element}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_lbrace{}}, _, _}:
              parse_expr_go(
                next_fuel,
                state,
                expr_pattern_properties_after{
                  parse_expr_go(next_fuel, state, expr_mode{1}, token, op, P.binary_accepted(op, 1)),
                  build,
                  element,
                },
                token,
                op,
                accepted
              )
            case _:
              parse_expr_go(next_fuel, state, expr_pattern_where{build, element, None{}}, token, op, accepted)

        case expr_pattern_properties_after{result, build, element}:
          match result:
            case P.parse_ok{expr_parse_value{properties}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_pattern_where{build, element, Some{properties}},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal pattern properties parser error", P.current_offset(state)}

        case expr_pattern_where{build, element, properties}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_where{}}, _, _}:
              +after_where = P.advance_state(state)
              +where_token = P.peek_token(after_where)
              +where_op = P.binary_op_from_token(where_token)
              parse_expr_go(
                next_fuel,
                after_where,
                expr_pattern_where_after{
                  parse_expr_go(
                    next_fuel,
                    after_where,
                    expr_mode{1},
                    where_token,
                    where_op,
                    P.binary_accepted(where_op, 1)
                  ),
                  build,
                  element,
                  properties,
                },
                where_token,
                where_op,
                P.binary_accepted(where_op, 1)
              )
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_pattern_step{PP.element_close(state, build, element, properties, None{})},
                token,
                op,
                accepted
              )

        case expr_pattern_where_after{result, build, element, properties}:
          match result:
            case P.parse_ok{expr_parse_value{predicate}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_pattern_step{PP.element_close(next_state, build, element, properties, Some{predicate})},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal pattern predicate parser error", P.current_offset(state)}

        case expr_extended_pattern_after{result}:
          match result:
            case P.parse_ok{pattern, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_extended_pattern_where_mode{pattern},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal pattern expression parser error", P.current_offset(state)}

        case expr_extended_pattern_where_mode{+pattern}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_where{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_extended_pattern_where_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  pattern,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_extended_pattern_projection_mode{pattern, None{}},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected WHERE or '|'", P.current_offset(state)}

        case expr_extended_pattern_where_after{result, +pattern}:
          match result:
            case P.parse_ok{expr_parse_value{where_expr}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_extended_pattern_pipe_mode{pattern, Some{where_expr}},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal pattern WHERE parser error", P.current_offset(state)}

        case expr_extended_pattern_pipe_mode{+pattern, +where_expr}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_extended_pattern_projection_mode{pattern, where_expr},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected '|'", P.current_offset(state)}

        case expr_extended_pattern_projection_mode{+pattern, +where_expr}:
          parse_expr_go(
            next_fuel,
            state,
            expr_extended_pattern_projection_after{
              parse_expr_go(
                next_fuel,
                state,
                expr_mode{1},
                token,
                op,
                P.binary_accepted(op, 1)
              ),
              pattern,
              where_expr,
            },
            token,
            op,
            P.binary_accepted(op, 1)
          )

        case expr_extended_pattern_projection_after{result, +pattern, +where_expr}:
          match result:
            case P.parse_ok{expr_parse_value{projection}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_extended_pattern_close_mode{pattern, where_expr, projection},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal pattern projection parser error", P.current_offset(state)}

        case expr_extended_pattern_close_mode{+pattern, +where_expr, projection}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              P.parse_ok{
                expr_parse_value{
                  A.expr_pattern_comprehension{
                    PP.pattern_comprehension_variable(pattern),
                    pattern,
                    where_expr,
                    projection,
                  }
                },
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected ']'", P.current_offset(state)}

        case expr_comprehension_list_after{result, variable}:
          match result:
            case P.parse_ok{expr_parse_value{list}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_comprehension_where_mode{variable, list},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal comprehension list parser error", P.current_offset(state)}

        case expr_comprehension_where_mode{+variable, +list}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_where{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_comprehension_where_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  variable,
                  list,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_comprehension_projection_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  variable,
                  list,
                  None{},
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              # [x IN list]: the elements themselves
              P.parse_ok{
                expr_parse_value{A.expr_list_comprehension{variable, list, None{}, A.expr_variable{variable}}},
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected WHERE, '|' or ']'", P.current_offset(state)}

        case expr_comprehension_where_after{result, +variable, +list}:
          match result:
            case P.parse_ok{expr_parse_value{where_expr}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_comprehension_projection_mode{variable, list, Some{where_expr}},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal comprehension WHERE parser error", P.current_offset(state)}

        case expr_comprehension_projection_mode{+variable, +list, +where_expr}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_comprehension_projection_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  variable,
                  list,
                  where_expr,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              # [x IN list WHERE p]: no projection, the elements themselves
              P.parse_ok{
                expr_parse_value{A.expr_list_comprehension{variable, list, where_expr, A.expr_variable{variable}}},
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected '|' or ']'", P.current_offset(state)}

        case expr_comprehension_projection_after{result, +variable, +list, +where_expr}:
          match result:
            case P.parse_ok{expr_parse_value{projection}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_comprehension_close_mode{variable, list, where_expr, projection},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal comprehension projection parser error", P.current_offset(state)}

        case expr_comprehension_close_mode{+variable, +list, +where_expr, projection}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              P.parse_ok{
                expr_parse_value{A.expr_list_comprehension{variable, list, where_expr, projection}},
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected ']'", P.current_offset(state)}

        case expr_list_item_after{result, acc}:
          match result:
            case P.parse_ok{expr_parse_value{item}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_list_after_mode{item, acc},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal list item parser error", P.current_offset(state)}

        case expr_list_after_mode{item, acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_comma{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_list_mode{item <> acc},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case T.cypher_token{T.token_symbol{T.symbol_rbracket{}}, _, _}:
              P.parse_ok{
                list_parse_value{List.reverse(&2, A.CypherExpr, item <> acc)},
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected ',' or ']'", P.current_offset(state)}

        case expr_args_mode{+acc, +distinct}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
              +items = List.reverse(&2, A.CypherExpr, acc)
              P.parse_ok{
                Bool.pick(
                  CypherExprParseValue,
                  distinct,
                  distinct_args_parse_value{items},
                  args_parse_value{items}
                ),
                P.advance_state(state),
              }
            case T.cypher_token{T.token_keyword{T.keyword_distinct{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              Bool.pick(
                P.CypherParse<CypherExprParseValue>,
                distinct,
                P.parse_error{"DISTINCT may only appear once", P.current_offset(state)},
                parse_expr_go(
                  next_fuel,
                  next_state,
                  expr_args_mode{Nil{}, True{}},
                  next_token,
                  next_op,
                  P.binary_accepted(next_op, 1)
                )
              )
            case T.cypher_token{T.token_symbol{T.symbol_star{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              Bool.pick(
                P.CypherParse<CypherExprParseValue>,
                distinct,
                P.parse_error{"DISTINCT cannot be combined with '*'", P.current_offset(state)},
                parse_expr_go(
                  next_fuel,
                  next_state,
                  expr_count_star_close_mode{},
                  next_token,
                  next_op,
                  P.binary_accepted(next_op, 1)
                )
              )
            case _:
              parse_expr_go(
                next_fuel,
                state,
                expr_args_item_after{
                  parse_expr_go(
                    next_fuel,
                    state,
                    expr_mode{1},
                    token,
                    op,
                    accepted
                  ),
                  acc,
                  distinct,
                },
                token,
                op,
                accepted
              )

        case expr_count_star_close_mode{}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
              P.parse_ok{star_parse_value{}, P.advance_state(state)}
            case _:
              P.parse_error{"expected ')' after '*'", P.current_offset(state)}

        case expr_args_item_after{result, acc, +distinct}:
          match result:
            case P.parse_ok{expr_parse_value{arg}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_args_after_mode{arg, acc, distinct},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal function argument parser error", P.current_offset(state)}

        case expr_args_after_mode{arg, acc, +distinct}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_comma{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              Bool.pick(
                P.CypherParse<CypherExprParseValue>,
                distinct,
                P.parse_error{"DISTINCT aggregates take one argument", P.current_offset(state)},
                parse_expr_go(
                  next_fuel,
                  next_state,
                  expr_args_mode{arg <> acc, False{}},
                  next_token,
                  next_op,
                  P.binary_accepted(next_op, 1)
                )
              )
            case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
              +items = List.reverse(&2, A.CypherExpr, arg <> acc)
              P.parse_ok{
                Bool.pick(
                  CypherExprParseValue,
                  distinct,
                  distinct_args_parse_value{items},
                  args_parse_value{items}
                ),
                P.advance_state(state),
              }
            case _:
              P.parse_error{"expected ',' or ')'", P.current_offset(state)}

        case expr_reduce_acc_after{result, +minimum}:
          match result:
            case P.parse_ok{accumulator, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_eq_mode{accumulator, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal reduce accumulator parser error", P.current_offset(state)}

        case expr_reduce_eq_mode{+accumulator, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_eq{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_init_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  accumulator,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected '=' in reduce", P.current_offset(state)}

        case expr_reduce_init_after{result, +accumulator, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{init}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_comma_mode{accumulator, init, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal reduce initial value parser error", P.current_offset(state)}

        case expr_reduce_comma_mode{+accumulator, +init, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_comma{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_var_after{P.parse_identifier(next_state), accumulator, init, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected ',' in reduce", P.current_offset(state)}

        case expr_reduce_var_after{result, +accumulator, +init, +minimum}:
          match result:
            case P.parse_ok{variable, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_in_mode{accumulator, init, variable, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal reduce variable parser error", P.current_offset(state)}

        case expr_reduce_in_mode{+accumulator, +init, +variable, +minimum}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_list_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  accumulator,
                  init,
                  variable,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected IN in reduce", P.current_offset(state)}

        case expr_reduce_list_after{result, +accumulator, +init, +variable, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{list}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_pipe_mode{accumulator, init, variable, list, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal reduce list parser error", P.current_offset(state)}

        case expr_reduce_pipe_mode{+accumulator, +init, +variable, +list, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_body_after{
                  parse_expr_go(
                    next_fuel,
                    next_state,
                    expr_mode{1},
                    next_token,
                    next_op,
                    P.binary_accepted(next_op, 1)
                  ),
                  accumulator,
                  init,
                  variable,
                  list,
                  minimum,
                },
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case _:
              P.parse_error{"expected '|' in reduce", P.current_offset(state)}

        case expr_reduce_body_after{result, +accumulator, +init, +variable, +list, +minimum}:
          match result:
            case P.parse_ok{expr_parse_value{body}, +next_state}:
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_reduce_close_mode{accumulator, init, variable, list, body, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, 1)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal reduce expression parser error", P.current_offset(state)}

        case expr_reduce_close_mode{+accumulator, +init, +variable, +list, body, +minimum}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              +next_op = P.binary_op_from_token(next_token)
              parse_expr_go(
                next_fuel,
                next_state,
                expr_postfix_mode{A.expr_reduce{accumulator, init, variable, list, body}, minimum},
                next_token,
                next_op,
                P.binary_accepted(next_op, minimum)
              )
            case _:
              P.parse_error{"expected ')' after reduce", P.current_offset(state)}

# --- Public entry points -----------------------------------------------------

def parse_extended_expression(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  +token = P.peek_token(state)
  +op = P.binary_op_from_token(token)
  expr_value(parse_expr_go(
    fuel,
    state,
    expr_mode{1},
    token,
    op,
    P.binary_accepted(op, 1)
  ))

def parse_extended_end_token(
  token: T.CypherToken,
  expr: A.CypherExpr,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{expr, state}
    case _:
      P.parse_error{"unexpected token after expression", P.current_offset(state)}

def parse_extended_end(
  expr: A.CypherExpr,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherExpr>:
  parse_extended_end_token(P.peek_token(state), expr, state)

def parse_extended_expression_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<A.CypherExpr>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +state : P.CypherParseState = P.cypher_parse_state{tokens, 0, fallback}
      P.parse_bind(
        A.CypherExpr,
        A.CypherExpr,
        parse_extended_expression(state, 1073741824n),
        expr => +next_state => parse_extended_end(expr, next_state)
      )

# a pattern in a clause (MATCH, CREATE, MERGE): comma-separated parts
def parse_pattern(+state: P.CypherParseState) -> P.CypherParse<A.CypherPattern>:
  +token = P.peek_token(state)
  +op = P.binary_op_from_token(token)
  pattern_value(parse_expr_go(
    1073741824n,
    state,
    expr_pattern_step{PP.pattern_begin(state, True{})},
    token,
    op,
    P.binary_accepted(op, 1)
  ))

# A SET or REMOVE target expression: parsed above every binary operator so
# the clause-level `=`, `:`, or `,` that follows is left unconsumed.
def parse_update_property_expression(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  +token = P.peek_token(state)
  +op = P.binary_op_from_token(token)
  expr_value(parse_expr_go(
    fuel,
    state,
    expr_mode{9},
    token,
    op,
    P.binary_accepted(op, 9)
  ))

def parse_extended_expression_text(+text: String) -> P.CypherParse<A.CypherExpr>:
  parse_extended_expression_lex(L.lex(text), text)

def parsed_extended_value(
  result: P.CypherParse<A.CypherExpr>
) -> Maybe<&2, A.CypherExpr>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

def relationship_pattern_fixture() -> A.CypherPattern:
  A.cypher_pattern{
    [A.pattern_part_anonymous{
      A.cypher_pattern_chain{
        A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
        [
          A.cypher_relationship_segment{
            A.cypher_relationship_pattern{
              A.direction_right{},
              None{},
              ["R"],
              A.range_none{},
              None{},
              None{},
            },
            A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
          },
        ],
      },
    }]
  }

# --- Laws --------------------------------------------------------------------

law parses_function_call:
  {parse_extended_expression_text("count(a)") == P.parse_ok{
    A.expr_function{
      "count",
      [A.expr_variable{"a"}],
      False{},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 8}],
      4,
      8,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_function_call():
  {==}

law parses_nested_function_call:
  {parse_extended_expression_text("f(g(a), [1, 2])") == P.parse_ok{
    A.expr_function{
      "f",
      [
        A.expr_function{
          "g",
          [A.expr_variable{"a"}],
          False{},
        },
        A.expr_list{
          [
            A.expr_literal{A.cypher_integer{1}},
            A.expr_literal{A.cypher_integer{2}},
          ],
        },
      ],
      False{},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 15}],
      13,
      15,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_nested_function_call():
  {==}

law parses_list_literal:
  {parse_extended_expression_text("[1,2]") == P.parse_ok{
    A.expr_list{
      [
        A.expr_literal{A.cypher_integer{1}},
        A.expr_literal{A.cypher_integer{2}},
      ]
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      5,
      5,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_list_literal():
  {==}

law parses_parenthesized_expression:
  {parse_extended_expression_text("(a + b) * c") == P.parse_ok{
    A.expr_binary{
      A.binary_mul{},
      A.expr_binary{
        A.binary_add{},
        A.expr_variable{"a"},
        A.expr_variable{"b"},
      },
      A.expr_variable{"c"},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 11}],
      7,
      11,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_parenthesized_expression():
  {==}

law float_atom_builds_float_literal:
  {float_atom_result(
    Some{FL.F64{1073217536, 0}},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 3}],
      0,
      3,
    }
  ) == P.parse_ok{
    A.expr_literal{A.cypher_float{FL.F64{1073217536, 0}}},
    P.cypher_parse_state{
      Nil{},
      1,
      3,
    },
  } : P.CypherParse<A.CypherExpr>}

def float_atom_builds_float_literal():
  {==}

law parses_map_literal:
  {parsed_extended_value(parse_extended_expression_text("{a: 1, b: 'x'}")) == Some{
    A.expr_map{
      [
        A.cypher_map_entry_expr{"a", A.expr_literal{A.cypher_integer{1}}},
        A.cypher_map_entry_expr{"b", A.expr_literal{A.cypher_string{"x"}}},
      ]
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_map_literal():
  {==}

law parses_index_and_slice:
  {parsed_extended_value(parse_extended_expression_text("xs[1..3]")) == Some{
    A.expr_slice{
      A.expr_variable{"xs"},
      Some{A.expr_literal{A.cypher_integer{1}}},
      Some{A.expr_literal{A.cypher_integer{3}}},
      None{},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_index_and_slice():
  {==}

law parses_index_expression:
  {parsed_extended_value(parse_extended_expression_text("xs[i + 1]")) == Some{
    A.expr_index{
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_add{},
        A.expr_variable{"i"},
        A.expr_literal{A.cypher_integer{1}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_index_expression():
  {==}

law parses_case_expression:
  {parsed_extended_value(parse_extended_expression_text(
    "CASE WHEN a > 1 THEN 'yes' ELSE 'no' END"
  )) == Some{
    A.expr_case{
      None{},
      [
        A.cypher_case_branch{
          None{},
          A.expr_binary{
            A.binary_gt{},
            A.expr_variable{"a"},
            A.expr_literal{A.cypher_integer{1}},
          },
          A.expr_literal{A.cypher_string{"yes"}},
        },
      ],
      Some{A.expr_literal{A.cypher_string{"no"}}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_case_expression():
  {==}

law parses_list_comprehension:
  {parsed_extended_value(parse_extended_expression_text(
    "[x IN xs WHERE x > 1 | x * 2]"
  )) == Some{
    A.expr_list_comprehension{
      "x",
      A.expr_variable{"xs"},
      Some{
        A.expr_binary{
          A.binary_gt{},
          A.expr_variable{"x"},
          A.expr_literal{A.cypher_integer{1}},
        }
      },
      A.expr_binary{
        A.binary_mul{},
        A.expr_variable{"x"},
        A.expr_literal{A.cypher_integer{2}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_list_comprehension():
  {==}

law parses_distinct_function:
  {parsed_extended_value(parse_extended_expression_text("count(DISTINCT x)")) == Some{
    A.expr_function{"count", [A.expr_variable{"x"}], True{}}
  } : Maybe<&2, A.CypherExpr>}

def parses_distinct_function():
  {==}

law parses_count_star:
  {parsed_extended_value(parse_extended_expression_text("count(*)")) == Some{
    A.expr_count_star{}
  } : Maybe<&2, A.CypherExpr>}

def parses_count_star():
  {==}

law parses_string_predicate:
  {parsed_extended_value(parse_extended_expression_text("s STARTS WITH 'a'")) == Some{
    A.expr_binary{
      A.binary_starts_with{},
      A.expr_variable{"s"},
      A.expr_literal{A.cypher_string{"a"}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_string_predicate():
  {==}

law parses_is_not_null:
  {parsed_extended_value(parse_extended_expression_text("a IS NOT NULL")) == Some{
    A.expr_binary{
      A.binary_is_not_null{},
      A.expr_variable{"a"},
      A.expr_literal{A.cypher_null{}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_is_not_null():
  {==}

law not_binds_below_comparison:
  {parsed_extended_value(parse_extended_expression_text("NOT a = b")) == Some{
    A.expr_unary{
      A.unary_not{},
      A.expr_binary{
        A.binary_eq{},
        A.expr_variable{"a"},
        A.expr_variable{"b"},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def not_binds_below_comparison():
  {==}

# ^ is left-associative in Cypher (the TCK's Precedence2: 4 ^ (3 + 2) ^ 3 = 4 ^ 15)
law exponentiation_is_left_associative:
  {parsed_extended_value(parse_extended_expression_text("a ^ b ^ c")) == Some{
    A.expr_binary{
      A.binary_pow{},
      A.expr_binary{
        A.binary_pow{},
        A.expr_variable{"a"},
        A.expr_variable{"b"},
      },
      A.expr_variable{"c"},
    }
  } : Maybe<&2, A.CypherExpr>}

def exponentiation_is_left_associative():
  {==}

law parses_whereless_list_comprehension:
  {parsed_extended_value(parse_extended_expression_text(
    "[i IN [1, 2] | i * 2]"
  )) == Some{
    A.expr_list_comprehension{
      "i",
      A.expr_list{[A.expr_literal{A.cypher_integer{1}}, A.expr_literal{A.cypher_integer{2}}]},
      None{},
      A.expr_binary{
        A.binary_mul{},
        A.expr_variable{"i"},
        A.expr_literal{A.cypher_integer{2}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_whereless_list_comprehension():
  {==}

law parses_temporal_literal:
  {parsed_extended_value(parse_extended_expression_text(
    "DATE '2026-11-27'"
  )) == Some{
    A.expr_literal{A.cypher_date{A.cypher_ymd{2026, 11, 27}}}
  } : Maybe<&2, A.CypherExpr>}

def parses_temporal_literal():
  {==}

law parses_label_predicate:
  {parsed_extended_value(parse_extended_expression_text(
    "a:Person"
  )) == Some{
    A.expr_label_test{A.expr_variable{"a"}, "Person"}
  } : Maybe<&2, A.CypherExpr>}

def parses_label_predicate():
  {==}

law parses_temporal_call:
  {parsed_extended_value(parse_extended_expression_text(
    "date('2026-11-27')"
  )) == Some{
    A.expr_function{
      "date",
      [A.expr_literal{A.cypher_string{"2026-11-27"}}],
      False{},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_temporal_call():
  {==}

law parses_local_datetime_literal:
  {parsed_extended_value(parse_extended_expression_text(
    "LOCALDATETIME '2026-11-27T09:00:00'"
  )) == Some{
    A.expr_literal{A.cypher_local_datetime{A.cypher_ymd{2026, 11, 27}, A.cypher_hms{9, 0, 0, 0}}}
  } : Maybe<&2, A.CypherExpr>}

def parses_local_datetime_literal():
  {==}

law parses_all_quantifier:
  {parsed_extended_value(parse_extended_expression_text(
    "all(x IN xs WHERE x > 0)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_all{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_gt{},
        A.expr_variable{"x"},
        A.expr_literal{A.cypher_integer{0}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_all_quantifier():
  {==}

law parses_any_quantifier:
  {parsed_extended_value(parse_extended_expression_text(
    "any(x IN xs WHERE x = 1)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_any{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_eq{},
        A.expr_variable{"x"},
        A.expr_literal{A.cypher_integer{1}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_any_quantifier():
  {==}

law parses_none_quantifier:
  {parsed_extended_value(parse_extended_expression_text(
    "none(x IN xs WHERE x > 0)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_none{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_gt{},
        A.expr_variable{"x"},
        A.expr_literal{A.cypher_integer{0}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_none_quantifier():
  {==}

law parses_single_quantifier:
  {parsed_extended_value(parse_extended_expression_text(
    "single(x IN xs WHERE x = 1)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_single{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_eq{},
        A.expr_variable{"x"},
        A.expr_literal{A.cypher_integer{1}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_single_quantifier():
  {==}

law parses_byte_array_literal:
  {parsed_extended_value(parse_extended_expression_text("b'Hi'")) == Some{
    A.expr_literal{A.cypher_bytes{[72, 105]}}
  } : Maybe<&2, A.CypherExpr>}

def parses_byte_array_literal():
  {==}

law parses_pattern_expression:
  {parsed_extended_value(parse_extended_expression_text(
    "(a)-[:R]->(b)"
  )) == Some{A.expr_pattern{relationship_pattern_fixture()}} : Maybe<&2, A.CypherExpr>}

def parses_pattern_expression():
  {==}

law parses_exists_expression:
  {parsed_extended_value(parse_extended_expression_text(
    "EXISTS ((a)-[:R]->(b))"
  )) == Some{A.expr_exists{relationship_pattern_fixture()}} : Maybe<&2, A.CypherExpr>}

def parses_exists_expression():
  {==}

law parses_pattern_comprehension:
  {parsed_extended_value(parse_extended_expression_text(
    "[(a)-[:R]->(b) | a]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      relationship_pattern_fixture(),
      None{},
      A.expr_variable{"a"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension():
  {==}

law parses_extended_pattern_comprehension:
  {parsed_extended_value(parse_extended_expression_text(
    "[(a)-[:R]->(b) WHERE size(b.name) > 0 | {item: a, ok: true}]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      relationship_pattern_fixture(),
      Some{
        A.expr_binary{
          A.binary_gt{},
          A.expr_function{
            "size",
            [A.expr_property{A.expr_variable{"b"}, "name"}],
            False{},
          },
          A.expr_literal{A.cypher_integer{0}},
        }
      },
      A.expr_map{
        [
          A.cypher_map_entry_expr{"item", A.expr_variable{"a"}},
          A.cypher_map_entry_expr{"ok", A.expr_literal{A.cypher_bool{True{}}}},
        ]
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_extended_pattern_comprehension():
  {==}

# --- Core expression laws ------------------------------------------------------

law parses_wide_integer_literal:
  {parse_extended_expression_text("9223372036854775807") == P.parse_ok{
    A.expr_literal{A.cypher_wide_integer{False{}, 2147483647, 4294967295}},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 19}],
      1,
      19,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_wide_integer_literal():
  {==}

law parses_minimum_integer_literal:
  {parse_extended_expression_text("-9223372036854775808") == P.parse_ok{
    A.expr_literal{A.cypher_wide_integer{True{}, 2147483648, 0}},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 20}],
      2,
      20,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_minimum_integer_literal():
  {==}

law rejects_integer_literal_overflow:
  {parse_extended_expression_text("9223372036854775808") == P.parse_error{"invalid integer literal", 0} : P.CypherParse<A.CypherExpr>}

def rejects_integer_literal_overflow():
  {==}

law parses_integer_literal:
  {parse_extended_expression_text("42") == P.parse_ok{
    A.expr_literal{A.cypher_integer{42}},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 2}],
      1,
      2,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_integer_literal():
  {==}

law parses_property_expression:
  {parse_extended_expression_text("a.name") == P.parse_ok{
    A.expr_property{A.expr_variable{"a"}, "name"},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 6}],
      3,
      6,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_property_expression():
  {==}

law parses_binary_precedence:
  {parse_extended_expression_text("a+b*c") == P.parse_ok{
    A.expr_binary{
      A.binary_add{},
      A.expr_variable{"a"},
      A.expr_binary{
        A.binary_mul{},
        A.expr_variable{"b"},
        A.expr_variable{"c"},
      },
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      5,
      5,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_binary_precedence():
  {==}

law parses_unary_expression:
  {parse_extended_expression_text("NOT a") == P.parse_ok{
    A.expr_unary{
      A.unary_not{},
      A.expr_variable{"a"},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      2,
      5,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_unary_expression():
  {==}

law rejects_incomplete_expression:
  {parse_extended_expression_text("a +") == P.parse_error{"expected expression", 3} : P.CypherParse<A.CypherExpr>}

def rejects_incomplete_expression():
  {==}
