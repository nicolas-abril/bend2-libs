import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./PatternParser.bend as PP
import ./ExtendedParser.bend as EP

# Updating-clause parser for the AST currently defined in Ast.bend.
#
# Supports CREATE, MERGE with ON CREATE/ON MATCH SET actions, SET, REMOVE,
# DELETE, DETACH DELETE, and FOREACH. Expressions are parsed by the extended
# expression parser and patterns by the graph-pattern parser.
#
# Label shorthand (SET n:Label) uses set_labels. Explicit =, +=, and -= updates
# use set_label_update so dynamic operands and operator identity are preserved.
#
# All recursive grammar work goes through parse_update_go. Continuation modes
# carry computed parser results, so FOREACH can contain updating clauses without
# mutual recursion between named definitions.

type CypherMergeActionKind is Data:
  merge_action_create{}
  merge_action_match{}

type CypherLabelOperator is Data:
  label_operator_assign{}
  label_operator_add{}
  label_operator_remove{}

type CypherSetAssignmentTarget is Data:
  set_assignment_variable{variable: String}
  set_assignment_property{}
  set_assignment_invalid{}

type CypherRemoveTarget is Data:
  remove_target_variable{variable: String}
  remove_target_property{}
  remove_target_invalid{}

type CypherUpdateParseValue is Data:
  update_clause_value{clause: A.CypherUpdatingClause}
  update_clauses_value{clauses: List<&2, A.CypherUpdatingClause>}

type CypherUpdateMode is Data:
  update_start_mode{}
  update_list_mode{acc: List<&2, A.CypherUpdatingClause>}
  update_list_after{
    result: P.CypherParse<CypherUpdateParseValue>,
    acc: List<&2, A.CypherUpdatingClause>,
  }
  update_create_after{result: P.CypherParse<A.CypherPattern>}
  update_merge_after{
    result: P.CypherParse<A.CypherPattern>,
    actions: List<&2, A.CypherMergeAction>,
  }
  update_merge_actions_mode{
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
  }
  update_merge_on_after{
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
  }
  update_merge_set_mode{
    kind: CypherMergeActionKind,
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
  }
  update_merge_items_after{
    kind: CypherMergeActionKind,
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
    result: P.CypherParse<List<&2, A.CypherSetItem>>,
  }
  update_set_after{result: P.CypherParse<List<&2, A.CypherSetItem>>}
  update_remove_after{result: P.CypherParse<List<&2, A.CypherRemoveItem>>}
  update_delete_keyword_after{detach: Bool}
  update_delete_after{
    detach: Bool,
    result: P.CypherParse<List<&2, A.CypherExpr>>,
  }
  update_foreach_variable_after{result: P.CypherParse<String>}
  update_foreach_open_after{}
  update_foreach_in_after{variable: String}
  update_foreach_list_after{
    variable: String,
    result: P.CypherParse<A.CypherExpr>,
  }
  update_foreach_pipe_after{variable: String, list: A.CypherExpr}
  update_foreach_body_mode{
    variable: String,
    list: A.CypherExpr,
    acc: List<&2, A.CypherUpdatingClause>,
  }
  update_foreach_body_after{
    result: P.CypherParse<CypherUpdateParseValue>,
    variable: String,
    list: A.CypherExpr,
    acc: List<&2, A.CypherUpdatingClause>,
  }
  update_foreach_clause_mode{
    variable: String,
    list: A.CypherExpr,
    clause: A.CypherUpdatingClause,
    acc: List<&2, A.CypherUpdatingClause>,
  }

# --- Shared helpers ----------------------------------------------------------

def make_merge_action(
  kind: CypherMergeActionKind,
  items: List<&2, A.CypherSetItem>
) -> A.CypherMergeAction:
  match kind:
    case merge_action_create{}:
      A.merge_on_create{items}
    case merge_action_match{}:
      A.merge_on_match{items}

# --- Non-empty comma-separated lists ----------------------------------------

def parse_expression_list(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  P.parse_comma_list(~A.CypherExpr, ~(state => EP.parse_extended_expression(state, 1073741824n)), state)

def parse_update_target_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +target: A.CypherExpr,
  +token: T.CypherToken
) -> P.CypherParse<A.CypherExpr>:
  match fuel:
    case 0n:
      P.parse_error{"update target fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match token:
        case T.cypher_token{T.token_symbol{T.symbol_dot{}}, _, _}:
          +next_state = P.advance_state(state)
          P.parse_bind(
            String,
            A.CypherExpr,
            P.parse_schema_name(next_state),
            name => +after_name =>
              parse_update_target_go(
                next_fuel,
                after_name,
                A.expr_property{target, name},
                P.peek_token(after_name)
              )
          )
        case _:
          P.parse_ok{target, state}

def parse_update_target(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherExpr>:
  Bool.pick(
    P.CypherParse<A.CypherExpr>,
    P.token_has_symbol(P.peek_token(state), T.symbol_lparen{}),
    EP.parse_update_property_expression(state, fuel),
    P.parse_bind(
      String,
      A.CypherExpr,
      P.parse_identifier(state),
      variable => +next_state =>
        parse_update_target_go(
          fuel,
          next_state,
          A.expr_variable{variable},
          P.peek_token(next_state)
        )
    )
  )

# --- SET items ---------------------------------------------------------------

def adjacent_symbol_pair(
  state: P.CypherParseState,
  first: T.CypherSymbol,
  second: T.CypherSymbol
) -> Bool:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      match tokens:
        case +current <> +next <> _:
          Bool.and(
            P.token_has_symbol(current, first),
            Bool.and(
              P.token_has_symbol(next, second),
              U32.is_eq(
                P.token_offset(next),
                U32.add(P.token_offset(current), 1)
              )
            )
          )
        case _:
          False{}

def label_operator_from_state(
  +state: P.CypherParseState
) -> Maybe<&2, CypherLabelOperator>:
  match state:
    case P.cypher_parse_state{tokens, _, _}:
      match tokens:
        case current <> _:
          match current:
            case T.cypher_token{T.token_symbol{T.symbol_eq{}}, _, _}:
              Some{label_operator_assign{}}
            case T.cypher_token{T.token_symbol{T.symbol_plus{}}, _, _}:
              Bool.pick(
                Maybe<&2, CypherLabelOperator>,
                adjacent_symbol_pair(state, T.symbol_plus{}, T.symbol_eq{}),
                Some{label_operator_add{}},
                None{}
              )
            case T.cypher_token{T.token_symbol{T.symbol_minus{}}, _, _}:
              Bool.pick(
                Maybe<&2, CypherLabelOperator>,
                adjacent_symbol_pair(state, T.symbol_minus{}, T.symbol_eq{}),
                Some{label_operator_remove{}},
                None{}
              )
            case _:
              None{}
        case Nil{}:
          None{}

def advance_label_operator(
  operator: CypherLabelOperator,
  +state: P.CypherParseState
) -> P.CypherParseState:
  match operator:
    case label_operator_assign{}:
      P.advance_state(state)
    case label_operator_add{}:
      P.advance_state(P.advance_state(state))
    case label_operator_remove{}:
      P.advance_state(P.advance_state(state))

def label_operation(operator: CypherLabelOperator) -> A.CypherLabelOperation:
  match operator:
    case label_operator_assign{}:
      A.label_operation_set{}
    case label_operator_add{}:
      A.label_operation_add{}
    case label_operator_remove{}:
      A.label_operation_remove{}

def parse_label_update_result(
  operator: CypherLabelOperator,
  variable: String,
  value: A.CypherExpr,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherSetItem>:
  +item : A.CypherSetItem = A.set_label_update{
    variable,
    label_operation(operator),
    value,
  }
  P.parse_ok{item, state}

def parse_set_label_value(
  variable: String,
  +operator: CypherLabelOperator,
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  +after_operator = advance_label_operator(operator, state)
  P.parse_bind(
    A.CypherExpr,
    A.CypherSetItem,
    EP.parse_extended_expression(after_operator, fuel),
    value => +next_state =>
      parse_label_update_result(operator, variable, value, next_state)
  )

def parse_set_labels_operator(
  variable: String,
  labels: List<&2, String>,
  operator: Maybe<&2, CypherLabelOperator>,
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  match operator:
    case Some{operation}:
      parse_set_label_value(
        variable,
        operation,
        state,
        fuel
      )
    case None{}:
      +item : A.CypherSetItem = A.set_labels{variable, labels}
      P.parse_ok{item, state}

def parse_set_labels(
  variable: String,
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  P.parse_bind(
    List<&2, String>,
    A.CypherSetItem,
    PP.parse_labels(state),
    labels => +next_state =>
      parse_set_labels_operator(
        variable,
        labels,
        label_operator_from_state(next_state),
        next_state,
        fuel
      )
  )

def classify_set_assignment_target(
  target: A.CypherExpr
) -> CypherSetAssignmentTarget:
  match target:
    case A.expr_variable{variable}:
      set_assignment_variable{variable}
    case A.expr_property{_, _}:
      set_assignment_property{}
    case _:
      set_assignment_invalid{}

def delete_exprs_have_label_test(exprs: List<&2, A.CypherExpr>) -> Bool:
  match exprs:
    case Nil{}:
      False{}
    case A.expr_label_test{_, _} <> _:
      True{}
    case _ <> rest:
      delete_exprs_have_label_test(rest)

def delete_exprs_result(
  result: P.CypherParse<List<&2, A.CypherExpr>>,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  match result:
    case P.parse_ok{+exprs, +next_state}:
      Bool.pick(
        P.CypherParse<List<&2, A.CypherExpr>>,
        delete_exprs_have_label_test(exprs),
        P.parse_error{"InvalidDelete", P.current_offset(state)},
        P.parse_ok{exprs, next_state}
      )
    case P.parse_error{message, offset}:
      P.parse_error{message, offset}
    case _:
      P.parse_error{"internal DELETE parser error", P.current_offset(state)}

def parse_set_assignment_value(
  kind: CypherSetAssignmentTarget,
  +target: A.CypherExpr,
  value: A.CypherExpr,
  +target_offset: U32,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherSetItem>:
  match kind:
    case set_assignment_variable{variable}:
      +item : A.CypherSetItem = A.set_variable{variable, value}
      P.parse_ok{item, state}
    case set_assignment_property{}:
      +item : A.CypherSetItem = A.set_property{target, value}
      P.parse_ok{item, state}
    case set_assignment_invalid{}:
      P.parse_error{"SET target must be a variable or property", target_offset}

def parse_set_assignment(
  +target: A.CypherExpr,
  +target_offset: U32,
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  P.parse_bind(
    A.CypherExpr,
    A.CypherSetItem,
    EP.parse_extended_expression(P.advance_state(state), fuel),
    value => +next_state =>
      parse_set_assignment_value(
        classify_set_assignment_target(target),
        target,
        value,
        target_offset,
        next_state
      )
  )

def parse_set_append_for_kind(
  kind: CypherSetAssignmentTarget,
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  match kind:
    case set_assignment_variable{variable}:
      P.parse_bind(
        A.CypherExpr,
        A.CypherSetItem,
        EP.parse_extended_expression(P.advance_state(P.advance_state(state)), fuel),
        value => +next_state => P.parse_ok{A.set_map_append{variable, value}, next_state}
      )
    case _:
      P.parse_error{"map updates require a variable", P.current_offset(state)}

def parse_set_target_token(
  token: T.CypherToken,
  kind: CypherSetAssignmentTarget,
  +target: A.CypherExpr,
  +target_offset: U32,
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_eq{}}, _, _}:
      parse_set_assignment(target, target_offset, state, fuel)
    case T.cypher_token{T.token_symbol{T.symbol_plus{}}, _, _}:
      Bool.pick(
        P.CypherParse<A.CypherSetItem>,
        adjacent_symbol_pair(state, T.symbol_plus{}, T.symbol_eq{}),
        parse_set_append_for_kind(kind, state, fuel),
        P.parse_error{"expected '=' or ':' after SET target", P.current_offset(state)}
      )
    case T.cypher_token{T.token_symbol{T.symbol_colon{}}, _, _}:
      match kind:
        case set_assignment_variable{variable}:
          parse_set_labels(variable, state, fuel)
        case _:
          P.parse_error{"label updates require a variable", P.current_offset(state)}
    case _:
      P.parse_error{"expected '=' or ':' after SET target", P.current_offset(state)}

def parse_set_after_target(
  +target: A.CypherExpr,
  +target_offset: U32,
  token: T.CypherToken,
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  parse_set_target_token(
    token,
    classify_set_assignment_target(target),
    target,
    target_offset,
    state,
    fuel
  )

def parse_set_item(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherSetItem>:
  +target_offset = P.current_offset(state)
  P.parse_bind(
    A.CypherExpr,
    A.CypherSetItem,
    parse_update_target(state, fuel),
    +target => +next_state =>
      parse_set_after_target(
        target,
        target_offset,
        P.peek_token(next_state),
        next_state,
        fuel
      )
  )

def parse_set_items(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherSetItem>>:
  P.parse_comma_list(~A.CypherSetItem, ~(state => parse_set_item(state, 1073741824n)), state)

# --- REMOVE items ------------------------------------------------------------

def classify_remove_target(target: A.CypherExpr) -> CypherRemoveTarget:
  match target:
    case A.expr_variable{variable}:
      remove_target_variable{variable}
    case A.expr_property{_, _}:
      remove_target_property{}
    case _:
      remove_target_invalid{}

def parse_remove_target_token(
  token: T.CypherToken,
  kind: CypherRemoveTarget,
  +target: A.CypherExpr,
  +target_offset: U32,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRemoveItem>:
  match token:
    case T.cypher_token{T.token_symbol{T.symbol_colon{}}, _, _}:
      match kind:
        case remove_target_variable{variable}:
          P.parse_bind(
            List<&2, String>,
            A.CypherRemoveItem,
            PP.parse_labels(state),
            labels => +next_state =>
              +item : A.CypherRemoveItem = A.remove_labels{variable, labels}
              P.parse_ok{item, next_state}
          )
        case _:
          P.parse_error{"label removal requires a variable", P.current_offset(state)}
    case _:
      match kind:
        case remove_target_property{}:
          +item : A.CypherRemoveItem = A.remove_property{target}
          P.parse_ok{item, state}
        case remove_target_variable{_}:
          P.parse_error{"expected ':' after REMOVE variable", P.current_offset(state)}
        case remove_target_invalid{}:
          P.parse_error{"REMOVE target must be a property or labeled variable", target_offset}

def parse_remove_after_target(
  +target: A.CypherExpr,
  +target_offset: U32,
  token: T.CypherToken,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherRemoveItem>:
  parse_remove_target_token(
    token,
    classify_remove_target(target),
    target,
    target_offset,
    state
  )

def parse_remove_item(
  +state: P.CypherParseState,
  fuel: Nat
) -> P.CypherParse<A.CypherRemoveItem>:
  +target_offset = P.current_offset(state)
  P.parse_bind(
    A.CypherExpr,
    A.CypherRemoveItem,
    parse_update_target(state, fuel),
    +target => +next_state =>
      parse_remove_after_target(
        target,
        target_offset,
        P.peek_token(next_state),
        next_state
      )
  )

def parse_remove_items(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherRemoveItem>>:
  P.parse_comma_list(~A.CypherRemoveItem, ~(state => parse_remove_item(state, 1073741824n)), state)

def update_clause_result(
  result: P.CypherParse<CypherUpdateParseValue>
) -> P.CypherParse<A.CypherUpdatingClause>:
  match result:
    case P.parse_ok{update_clause_value{clause}, state}:
      P.parse_ok{clause, state}
    case P.parse_error{message, offset}:
      P.parse_error{message, offset}
    case _:
      P.parse_error{"internal updating clause parser error", 0}

# --- Fuel-first updating-clause state machine --------------------------------

def token_starts_update(token: T.CypherToken) -> Bool:
  match token:
    case T.cypher_token{T.token_keyword{T.keyword_create{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_merge{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_delete{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_detach{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_remove{}}, _, _}:
      True{}
    case T.cypher_token{T.token_keyword{T.keyword_foreach{}}, _, _}:
      True{}
    case _:
      False{}

def parse_update_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  mode: CypherUpdateMode,
  +token: T.CypherToken
) -> P.CypherParse<CypherUpdateParseValue>:
  match fuel:
    case 0n:
      P.parse_error{"update fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match mode:
        case update_start_mode{}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_create{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_create_after{EP.parse_pattern(next_state)},
                P.peek_token(next_state)
              )
            case T.cypher_token{T.token_keyword{T.keyword_merge{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_after{EP.parse_pattern(next_state), Nil{}},
                P.peek_token(next_state)
              )
            case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_set_after{parse_set_items(next_state, next_fuel)},
                P.peek_token(next_state)
              )
            case T.cypher_token{T.token_keyword{T.keyword_remove{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_remove_after{parse_remove_items(next_state, next_fuel)},
                P.peek_token(next_state)
              )
            case T.cypher_token{T.token_keyword{T.keyword_delete{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_delete_after{
                  False{},
                  delete_exprs_result(parse_expression_list(next_state, next_fuel), state),
                },
                P.peek_token(next_state)
              )
            case T.cypher_token{T.token_keyword{T.keyword_detach{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_delete_keyword_after{True{}},
                P.peek_token(next_state)
              )
            case T.cypher_token{T.token_keyword{T.keyword_foreach{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_open_after{},
                P.peek_token(next_state)
              )
            case _:
              P.parse_error{"expected updating clause", P.current_offset(state)}

        case update_list_mode{acc}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_create{}}, _, _}:
              parse_update_go(
                next_fuel,
                state,
                update_list_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  acc,
                },
                token
              )
            case T.cypher_token{T.token_keyword{T.keyword_merge{}}, _, _}:
              parse_update_go(
                next_fuel,
                state,
                update_list_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  acc,
                },
                token
              )
            case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
              parse_update_go(
                next_fuel,
                state,
                update_list_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  acc,
                },
                token
              )
            case T.cypher_token{T.token_keyword{T.keyword_remove{}}, _, _}:
              parse_update_go(
                next_fuel,
                state,
                update_list_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  acc,
                },
                token
              )
            case T.cypher_token{T.token_keyword{T.keyword_delete{}}, _, _}:
              parse_update_go(
                next_fuel,
                state,
                update_list_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  acc,
                },
                token
              )
            case T.cypher_token{T.token_keyword{T.keyword_detach{}}, _, _}:
              parse_update_go(
                next_fuel,
                state,
                update_list_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  acc,
                },
                token
              )
            case T.cypher_token{T.token_keyword{T.keyword_foreach{}}, _, _}:
              parse_update_go(
                next_fuel,
                state,
                update_list_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  acc,
                },
                token
              )
            case _:
              P.parse_ok{update_clauses_value{List.reverse(&2, A.CypherUpdatingClause, acc)}, state}

        case update_list_after{result, acc}:
          match result:
            case P.parse_ok{update_clause_value{clause}, +next_state}:
              parse_update_go(
                next_fuel,
                next_state,
                update_list_mode{clause <> acc},
                P.peek_token(next_state)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal updating list parser error", P.current_offset(state)}

        case update_create_after{result}:
          match result:
            case P.parse_ok{pattern, +next_state}:
              +next_token = P.peek_token(next_state)
              +clause : A.CypherUpdatingClause = A.clause_create{pattern}
              P.parse_ok{update_clause_value{clause}, next_state}
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_merge_after{result, actions}:
          match result:
            case P.parse_ok{pattern, +next_state}:
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_actions_mode{pattern, actions},
                P.peek_token(next_state)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_merge_actions_mode{pattern, actions}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_on{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_on_after{pattern, actions},
                P.peek_token(next_state)
              )
            case _:
              +clause : A.CypherUpdatingClause = A.clause_merge{pattern, actions}
              P.parse_ok{update_clause_value{clause}, state}

        case update_merge_on_after{pattern, actions}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_create{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_set_mode{merge_action_create{}, pattern, actions},
                P.peek_token(next_state)
              )
            case T.cypher_token{T.token_keyword{T.keyword_match{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_set_mode{merge_action_match{}, pattern, actions},
                P.peek_token(next_state)
              )
            case _:
              P.parse_error{"expected CREATE or MATCH after ON", P.current_offset(state)}

        case update_merge_set_mode{kind, pattern, actions}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_items_after{
                  kind,
                  pattern,
                  actions,
                  parse_set_items(next_state, next_fuel),
                },
                P.peek_token(next_state)
              )
            case _:
              P.parse_error{"expected keyword", P.current_offset(state)}

        case update_merge_items_after{kind, pattern, actions, result}:
          match result:
            case P.parse_ok{items, +next_state}:
              +action = make_merge_action(kind, items)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_actions_mode{pattern, action <> actions},
                P.peek_token(next_state)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_set_after{result}:
          match result:
            case P.parse_ok{items, +next_state}:
              +clause : A.CypherUpdatingClause = A.clause_set{items}
              P.parse_ok{update_clause_value{clause}, next_state}
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_remove_after{result}:
          match result:
            case P.parse_ok{items, +next_state}:
              +clause : A.CypherUpdatingClause = A.clause_remove{items}
              P.parse_ok{update_clause_value{clause}, next_state}
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_delete_keyword_after{detach}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_delete{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_delete_after{
                  detach,
                  delete_exprs_result(parse_expression_list(next_state, next_fuel), state),
                },
                P.peek_token(next_state)
              )
            case _:
              P.parse_error{"expected keyword", P.current_offset(state)}

        case update_delete_after{detach, result}:
          match result:
            case P.parse_ok{expressions, +next_state}:
              +clause : A.CypherUpdatingClause = A.clause_delete{detach, expressions}
              P.parse_ok{update_clause_value{clause}, next_state}
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_foreach_open_after{}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_variable_after{P.parse_identifier(next_state)},
                P.peek_token(next_state)
              )
            case _:
              P.parse_error{"expected symbol", P.current_offset(state)}

        case update_foreach_variable_after{result}:
          match result:
            case P.parse_ok{variable, +next_state}:
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_in_after{variable},
                P.peek_token(next_state)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_foreach_in_after{variable}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_list_after{
                  variable,
                  EP.parse_extended_expression(next_state, next_fuel),
                },
                P.peek_token(next_state)
              )
            case _:
              P.parse_error{"expected keyword", P.current_offset(state)}

        case update_foreach_list_after{variable, result}:
          match result:
            case P.parse_ok{list, +next_state}:
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_pipe_after{variable, list},
                P.peek_token(next_state)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_foreach_pipe_after{variable, list}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
              +next_state = P.advance_state(state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_body_mode{variable, list, Nil{}},
                P.peek_token(next_state)
              )
            case _:
              P.parse_error{"expected symbol", P.current_offset(state)}

        case update_foreach_body_mode{variable, list, acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
              P.parse_error{"expected updating clause in FOREACH", P.current_offset(state)}
            case _:
              parse_update_go(
                next_fuel,
                state,
                update_foreach_body_after{
                  parse_update_go(next_fuel, state, update_start_mode{}, token),
                  variable,
                  list,
                  acc,
                },
                token
              )

        case update_foreach_body_after{result, variable, list, acc}:
          match result:
            case P.parse_ok{update_clause_value{clause}, +next_state}:
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_clause_mode{variable, list, clause, acc},
                P.peek_token(next_state)
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}
            case _:
              P.parse_error{"internal FOREACH parser error", P.current_offset(state)}

        # FOREACH (x IN list | clause clause ...): the body's updating clauses
        # follow one another (as in Neo4j); ')' ends it
        case update_foreach_clause_mode{+variable, +list, +clause, +acc}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_rparen{}}, _, _}:
              +foreach_clause : A.CypherUpdatingClause = A.clause_foreach{
                variable,
                list,
                List.reverse(&2, A.CypherUpdatingClause, clause <> acc),
              }
              P.parse_ok{update_clause_value{foreach_clause}, P.advance_state(state)}
            case +other:
              Bool.pick(
                P.CypherParse<CypherUpdateParseValue>,
                token_starts_update(other),
                parse_update_go(next_fuel, state, update_foreach_body_mode{variable, list, clause <> acc}, other),
                P.parse_error{"expected an updating clause or ')' in FOREACH", P.current_offset(state)}
              )

# --- Public entry points -----------------------------------------------------

def parse_update_clause(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherUpdatingClause>:
  update_clause_result(parse_update_go(fuel, state, update_start_mode{}, P.peek_token(state)))

def parse_update_clause_text(+text: String) -> P.CypherParse<A.CypherUpdatingClause>:
  P.parse_whole(~A.CypherUpdatingClause, ~(+state => parse_update_clause(state, 1073741824n)), "updating clause", text)
