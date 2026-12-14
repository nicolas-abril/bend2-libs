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

def parsed_value(
  A: Data,
  result: P.CypherParse<A>
) -> Maybe<&2, A>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

def update_fuel(state: P.CypherParseState) -> Nat:
  # fuel only makes the parse provably terminate: a constant (counting tokens each time was quadratic)
  1073741824n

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

def parse_expression_list_tail_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherExpr>,
  comma: Bool
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  match fuel:
    case 0n:
      P.parse_error{"updating list fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match comma:
        case False{}:
          P.parse_ok{List.reverse(&2, A.CypherExpr, acc), state}
        case True{}:
          +next_state = P.advance_state(state)
          P.parse_bind(
            A.CypherExpr,
            List<&2, A.CypherExpr>,
            EP.parse_extended_expression(next_state, next_fuel),
            item => +after_item =>
              parse_expression_list_tail_go(
                next_fuel,
                after_item,
                item <> acc,
                P.token_has_symbol(P.peek_token(after_item), T.symbol_comma{})
              )
          )

def parse_expression_list(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherExpr>>:
  P.parse_bind(
    A.CypherExpr,
    List<&2, A.CypherExpr>,
    EP.parse_extended_expression(state, fuel),
    item => +next_state =>
      parse_expression_list_tail_go(
        fuel,
        next_state,
        [item],
        P.token_has_symbol(P.peek_token(next_state), T.symbol_comma{})
      )
  )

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
              +next_token = P.peek_token(after_name)
              parse_update_target_go(
                next_fuel,
                after_name,
                A.expr_property{target, name},
                next_token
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
        +next_token = P.peek_token(next_state)
        parse_update_target_go(
          fuel,
          next_state,
          A.expr_variable{variable},
          next_token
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

def parse_set_items_tail_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherSetItem>,
  comma: Bool
) -> P.CypherParse<List<&2, A.CypherSetItem>>:
  match fuel:
    case 0n:
      P.parse_error{"updating list fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match comma:
        case False{}:
          P.parse_ok{List.reverse(&2, A.CypherSetItem, acc), state}
        case True{}:
          +next_state = P.advance_state(state)
          P.parse_bind(
            A.CypherSetItem,
            List<&2, A.CypherSetItem>,
            parse_set_item(next_state, next_fuel),
            item => +after_item =>
              parse_set_items_tail_go(
                next_fuel,
                after_item,
                item <> acc,
                P.token_has_symbol(P.peek_token(after_item), T.symbol_comma{})
              )
          )

def parse_set_items(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherSetItem>>:
  P.parse_bind(
    A.CypherSetItem,
    List<&2, A.CypherSetItem>,
    parse_set_item(state, fuel),
    item => +next_state =>
      parse_set_items_tail_go(
        fuel,
        next_state,
        [item],
        P.token_has_symbol(P.peek_token(next_state), T.symbol_comma{})
      )
  )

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

def parse_remove_items_tail_go(
  +fuel: Nat,
  +state: P.CypherParseState,
  +acc: List<&2, A.CypherRemoveItem>,
  comma: Bool
) -> P.CypherParse<List<&2, A.CypherRemoveItem>>:
  match fuel:
    case 0n:
      P.parse_error{"updating list fuel exhausted", P.current_offset(state)}
    case 1n+next_fuel:
      match comma:
        case False{}:
          P.parse_ok{List.reverse(&2, A.CypherRemoveItem, acc), state}
        case True{}:
          +next_state = P.advance_state(state)
          P.parse_bind(
            A.CypherRemoveItem,
            List<&2, A.CypherRemoveItem>,
            parse_remove_item(next_state, next_fuel),
            item => +after_item =>
              parse_remove_items_tail_go(
                next_fuel,
                after_item,
                item <> acc,
                P.token_has_symbol(P.peek_token(after_item), T.symbol_comma{})
              )
          )

def parse_remove_items(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherRemoveItem>>:
  P.parse_bind(
    A.CypherRemoveItem,
    List<&2, A.CypherRemoveItem>,
    parse_remove_item(state, fuel),
    item => +next_state =>
      parse_remove_items_tail_go(
        fuel,
        next_state,
        [item],
        P.token_has_symbol(P.peek_token(next_state), T.symbol_comma{})
      )
  )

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

def update_clauses_result(
  result: P.CypherParse<CypherUpdateParseValue>
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  match result:
    case P.parse_ok{update_clauses_value{clauses}, state}:
      P.parse_ok{clauses, state}
    case P.parse_error{message, offset}:
      P.parse_error{message, offset}
    case _:
      P.parse_error{"internal updating clauses parser error", 0}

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
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_create_after{EP.parse_pattern(next_state)},
                next_token
              )
            case T.cypher_token{T.token_keyword{T.keyword_merge{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_after{EP.parse_pattern(next_state), Nil{}},
                next_token
              )
            case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_set_after{parse_set_items(next_state, next_fuel)},
                next_token
              )
            case T.cypher_token{T.token_keyword{T.keyword_remove{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_remove_after{parse_remove_items(next_state, next_fuel)},
                next_token
              )
            case T.cypher_token{T.token_keyword{T.keyword_delete{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_delete_after{
                  False{},
                  delete_exprs_result(parse_expression_list(next_state, next_fuel), state),
                },
                next_token
              )
            case T.cypher_token{T.token_keyword{T.keyword_detach{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_delete_keyword_after{True{}},
                next_token
              )
            case T.cypher_token{T.token_keyword{T.keyword_foreach{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_open_after{},
                next_token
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
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_list_mode{clause <> acc},
                next_token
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
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_actions_mode{pattern, actions},
                next_token
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_merge_actions_mode{pattern, actions}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_on{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_on_after{pattern, actions},
                next_token
              )
            case _:
              +clause : A.CypherUpdatingClause = A.clause_merge{pattern, actions}
              P.parse_ok{update_clause_value{clause}, state}

        case update_merge_on_after{pattern, actions}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_create{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_set_mode{merge_action_create{}, pattern, actions},
                next_token
              )
            case T.cypher_token{T.token_keyword{T.keyword_match{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_set_mode{merge_action_match{}, pattern, actions},
                next_token
              )
            case _:
              P.parse_error{"expected CREATE or MATCH after ON", P.current_offset(state)}

        case update_merge_set_mode{kind, pattern, actions}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_set{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_items_after{
                  kind,
                  pattern,
                  actions,
                  parse_set_items(next_state, next_fuel),
                },
                next_token
              )
            case _:
              P.parse_error{"expected keyword", P.current_offset(state)}

        case update_merge_items_after{kind, pattern, actions, result}:
          match result:
            case P.parse_ok{items, +next_state}:
              +action = make_merge_action(kind, items)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_merge_actions_mode{pattern, action <> actions},
                next_token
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
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_delete_after{
                  detach,
                  delete_exprs_result(parse_expression_list(next_state, next_fuel), state),
                },
                next_token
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
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_variable_after{P.parse_identifier(next_state)},
                next_token
              )
            case _:
              P.parse_error{"expected symbol", P.current_offset(state)}

        case update_foreach_variable_after{result}:
          match result:
            case P.parse_ok{variable, +next_state}:
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_in_after{variable},
                next_token
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_foreach_in_after{variable}:
          match token:
            case T.cypher_token{T.token_keyword{T.keyword_in{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_list_after{
                  variable,
                  EP.parse_extended_expression(next_state, next_fuel),
                },
                next_token
              )
            case _:
              P.parse_error{"expected keyword", P.current_offset(state)}

        case update_foreach_list_after{variable, result}:
          match result:
            case P.parse_ok{list, +next_state}:
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_pipe_after{variable, list},
                next_token
              )
            case P.parse_error{message, offset}:
              P.parse_error{message, offset}

        case update_foreach_pipe_after{variable, list}:
          match token:
            case T.cypher_token{T.token_symbol{T.symbol_pipe{}}, _, _}:
              +next_state = P.advance_state(state)
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_body_mode{variable, list, Nil{}},
                next_token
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
              +next_token = P.peek_token(next_state)
              parse_update_go(
                next_fuel,
                next_state,
                update_foreach_clause_mode{variable, list, clause, acc},
                next_token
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

def parse_succeeds(A: Data, r: P.CypherParse<A>) -> Bool:
  match r:
    case P.parse_ok{_, _}:
      True{}
    case P.parse_error{_, _}:
      False{}

# --- Public entry points -----------------------------------------------------

def parse_update_clause(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<A.CypherUpdatingClause>:
  +token = P.peek_token(state)
  update_clause_result(parse_update_go(fuel, state, update_start_mode{}, token))

def parse_updating_clauses(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  +token = P.peek_token(state)
  update_clauses_result(parse_update_go(fuel, state, update_list_mode{Nil{}}, token))

def parse_update_end_token(
  token: T.CypherToken,
  clause: A.CypherUpdatingClause,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherUpdatingClause>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{clause, state}
    case _:
      P.parse_error{"unexpected token after updating clause", P.current_offset(state)}

def parse_update_end(
  clause: A.CypherUpdatingClause,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherUpdatingClause>:
  parse_update_end_token(P.peek_token(state), clause, state)

def parse_update_clause_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<A.CypherUpdatingClause>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +state : P.CypherParseState = P.cypher_parse_state{tokens, 0, fallback}
      P.parse_bind(
        A.CypherUpdatingClause,
        A.CypherUpdatingClause,
        parse_update_clause(state, update_fuel(state)),
        clause => +next_state => parse_update_end(clause, next_state)
      )

def parse_update_clause_text(+text: String) -> P.CypherParse<A.CypherUpdatingClause>:
  parse_update_clause_lex(L.lex(text), text)

def parse_updating_clauses_end_token(
  token: T.CypherToken,
  clauses: List<&2, A.CypherUpdatingClause>,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{clauses, state}
    case _:
      P.parse_error{"unexpected token after updating clauses", P.current_offset(state)}

def parse_updating_clauses_end(
  clauses: List<&2, A.CypherUpdatingClause>,
  +state: P.CypherParseState
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  parse_updating_clauses_end_token(P.peek_token(state), clauses, state)

def parse_updating_clauses_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +fallback = U32.from_nat(String.length(text))
      +state : P.CypherParseState = P.cypher_parse_state{tokens, 0, fallback}
      P.parse_bind(
        List<&2, A.CypherUpdatingClause>,
        List<&2, A.CypherUpdatingClause>,
        parse_updating_clauses(state, update_fuel(state)),
        clauses => +next_state => parse_updating_clauses_end(clauses, next_state)
      )

def parse_updating_clauses_text(
  +text: String
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  parse_updating_clauses_lex(L.lex(text), text)

# --- Checked laws ------------------------------------------------------------

law parses_create:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "CREATE (a:Person)-[:KNOWS]->(b:Person)"
  )) == Some{
    A.clause_create{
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
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_create():
  {==}

law parses_merge_actions:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "MERGE (a:Person) ON CREATE SET a.created = true ON MATCH SET a.seen = false"
  )) == Some{
    A.clause_merge{
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
            Nil{},
          },
        }],
      },
      [
        A.merge_on_match{
          [
            A.set_property{
              A.expr_property{A.expr_variable{"a"}, "seen"},
              A.expr_literal{A.cypher_bool{False{}}},
            },
          ],
        },
        A.merge_on_create{
          [
            A.set_property{
              A.expr_property{A.expr_variable{"a"}, "created"},
              A.expr_literal{A.cypher_bool{True{}}},
            },
          ],
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_merge_actions():
  {==}

law parses_merge_without_actions:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "MERGE (n:Person)"
  )) == Some{
    A.clause_merge{
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"n"}, ["Person"], None{}, None{}},
            Nil{},
          },
        }],
      },
      Nil{},
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_merge_without_actions():
  {==}

law parses_set_items:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "SET n.name = 'Ada', n = n, n:Person:Employee"
  )) == Some{
    A.clause_set{
      [
        A.set_property{
          A.expr_property{A.expr_variable{"n"}, "name"},
          A.expr_literal{A.cypher_string{"Ada"}},
        },
        A.set_variable{"n", A.expr_variable{"n"}},
        A.set_labels{"n", ["Person", "Employee"]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_set_items():
  {==}

law parses_parenthesized_set_target:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "SET (n).name = 'neo4j'"
  )) == Some{
    A.clause_set{
      [
        A.set_property{
          A.expr_property{A.expr_variable{"n"}, "name"},
          A.expr_literal{A.cypher_string{"neo4j"}},
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_parenthesized_set_target():
  {==}

law rejects_label_as_delete_target:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text("DELETE n:T")) == None{} : Maybe<&2, A.CypherUpdatingClause>}

def rejects_label_as_delete_target():
  {==}

law parses_set_equality_value:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "SET n = a = b"
  )) == Some{
    A.clause_set{
      [
        A.set_variable{
          "n",
          A.expr_binary{A.binary_eq{}, A.expr_variable{"a"}, A.expr_variable{"b"}},
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_set_equality_value():
  {==}

law parses_label_assignment:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "SET n:Person = ['Employee', 'Admin']"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_set{},
          A.expr_list{
            [
              A.expr_literal{A.cypher_string{"Employee"}},
              A.expr_literal{A.cypher_string{"Admin"}},
            ]
          },
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_label_assignment():
  {==}

law parses_label_addition:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "SET n:Person += ['Employee']"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_add{},
          A.expr_list{[A.expr_literal{A.cypher_string{"Employee"}}]},
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_label_addition():
  {==}

law parses_label_removal:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "SET n:Person -= ['Employee']"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_remove{},
          A.expr_list{[A.expr_literal{A.cypher_string{"Employee"}}]},
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_label_removal():
  {==}

law parses_remove_items:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "REMOVE n.name, n:Person:Employee"
  )) == Some{
    A.clause_remove{
      [
        A.remove_property{A.expr_property{A.expr_variable{"n"}, "name"}},
        A.remove_labels{"n", ["Person", "Employee"]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_remove_items():
  {==}

law parses_delete:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "DELETE a, b, keep([1, 2])"
  )) == Some{
    A.clause_delete{
      False{},
      [
        A.expr_variable{"a"},
        A.expr_variable{"b"},
        A.expr_function{
          "keep",
          [A.expr_list{
            [
              A.expr_literal{A.cypher_integer{1}},
              A.expr_literal{A.cypher_integer{2}},
            ],
          }],
          False{},
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_delete():
  {==}

law parses_detach_delete:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "DETACH DELETE a, b"
  )) == Some{
    A.clause_delete{
      True{},
      [A.expr_variable{"a"}, A.expr_variable{"b"}],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_detach_delete():
  {==}

law parses_foreach_updates:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "FOREACH (x IN [1, 2] | CREATE (n:Item) SET n.value = x REMOVE n.old DELETE n)"
  )) == Some{
    A.clause_foreach{
      "x",
      A.expr_list{
        [
          A.expr_literal{A.cypher_integer{1}},
          A.expr_literal{A.cypher_integer{2}},
        ],
      },
      [
        A.clause_create{
          A.cypher_pattern{
            [A.pattern_part_anonymous{
              A.cypher_pattern_chain{
                A.cypher_node_pattern{
                  Some{"n"},
                  ["Item"],
                  None{},
                  None{},
                },
                Nil{},
              },
            }],
          },
        },
        A.clause_set{
          [
            A.set_property{
              A.expr_property{A.expr_variable{"n"}, "value"},
              A.expr_variable{"x"},
            },
          ],
        },
        A.clause_remove{
          [A.remove_property{A.expr_property{A.expr_variable{"n"}, "old"}}],
        },
        A.clause_delete{False{}, [A.expr_variable{"n"}]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_foreach_updates():
  {==}

law parses_nested_foreach:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "FOREACH (x IN [1] | FOREACH (y IN [x] | SET y.ready = true) DETACH DELETE x)"
  )) == Some{
    A.clause_foreach{
      "x",
      A.expr_list{[A.expr_literal{A.cypher_integer{1}}]},
      [
        A.clause_foreach{
          "y",
          A.expr_list{[A.expr_variable{"x"}]},
          [
            A.clause_set{
              [
                A.set_property{
                  A.expr_property{A.expr_variable{"y"}, "ready"},
                  A.expr_literal{A.cypher_bool{True{}}},
                },
              ],
            },
          ],
        },
        A.clause_delete{True{}, [A.expr_variable{"x"}]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_nested_foreach():
  {==}

law parses_updating_clause_sequence:
  {parsed_value(List<&2, A.CypherUpdatingClause>, parse_updating_clauses_text(
    "CREATE (n) SET n.ready = true DELETE n"
  )) == Some{
    [
      A.clause_create{
        A.cypher_pattern{
          [A.pattern_part_anonymous{
            A.cypher_pattern_chain{
              A.cypher_node_pattern{Some{"n"}, Nil{}, None{}, None{}},
              Nil{},
            },
          }],
        },
      },
      A.clause_set{
        [
          A.set_property{
            A.expr_property{A.expr_variable{"n"}, "ready"},
            A.expr_literal{A.cypher_bool{True{}}},
          },
        ],
      },
      A.clause_delete{False{}, [A.expr_variable{"n"}]},
    ],
  } : Maybe<&2, List<&2, A.CypherUpdatingClause>>}

def parses_updating_clause_sequence():
  {==}

law rejects_create_without_pattern:
  {parse_update_clause_text("CREATE") == P.parse_error{"expected symbol", 6} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_create_without_pattern():
  {==}

law rejects_merge_without_action_kind:
  {parse_update_clause_text("MERGE (n) ON SET n.x = 1") == P.parse_error{
    "expected CREATE or MATCH after ON",
    13,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_merge_without_action_kind():
  {==}

law rejects_merge_action_without_set:
  {parse_update_clause_text("MERGE (n) ON CREATE REMOVE n.x") == P.parse_error{
    "expected keyword",
    20,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_merge_action_without_set():
  {==}

law rejects_set_without_value:
  {parse_update_clause_text("SET n =") == P.parse_error{"expected expression", 7} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_set_without_value():
  {==}

law rejects_set_without_target:
  {parse_update_clause_text("SET") == P.parse_error{"expected identifier", 3} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_set_without_target():
  {==}

law rejects_label_update_on_expression:
  {parse_update_clause_text("SET n.x:Person") == P.parse_error{
    "label updates require a variable",
    7,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_label_update_on_expression():
  {==}

law rejects_split_label_operator:
  {parse_update_clause_text("SET n:Person + = ['Employee']") == P.parse_error{
    "unexpected token after updating clause",
    13,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_split_label_operator():
  {==}

law parses_dynamic_label_update:
  {parsed_value(A.CypherUpdatingClause, parse_update_clause_text(
    "SET n:Person += $labels"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_add{},
          A.expr_parameter{"labels"},
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_dynamic_label_update():
  {==}

law rejects_trailing_set_comma:
  {parse_update_clause_text("SET n = 1,") == P.parse_error{"expected identifier", 10} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_trailing_set_comma():
  {==}

law rejects_remove_variable_without_label:
  {parse_update_clause_text("REMOVE n") == P.parse_error{
    "expected ':' after REMOVE variable",
    8,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_remove_variable_without_label():
  {==}

law rejects_delete_without_expression:
  {parse_update_clause_text("DELETE") == P.parse_error{"expected expression", 6} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_delete_without_expression():
  {==}

law rejects_detach_without_delete:
  {parse_update_clause_text("DETACH n") == P.parse_error{"expected keyword", 7} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_detach_without_delete():
  {==}

law rejects_foreach_without_in:
  {parse_update_clause_text("FOREACH (x xs)") == P.parse_error{"expected keyword", 11} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_foreach_without_in():
  {==}

law rejects_foreach_without_pipe:
  {parse_update_clause_text("FOREACH (x IN [])") == P.parse_error{"expected symbol", 16} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_foreach_without_pipe():
  {==}

law rejects_empty_foreach_body:
  {parse_update_clause_text("FOREACH (x IN [] | )") == P.parse_error{
    "expected updating clause in FOREACH",
    19,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_empty_foreach_body():
  {==}

# a FOREACH body is a sequence of updating clauses (as in Neo4j), not '|'-separated
law accepts_foreach_update_sequence:
  {parse_succeeds(A.CypherUpdatingClause, parse_update_clause_text("FOREACH (x IN [] | CREATE (n) SET n.x = 1)")) == True{} : Bool}

def accepts_foreach_update_sequence():
  {==}

law rejects_pipe_between_foreach_updates:
  {parse_update_clause_text("FOREACH (x IN [] | CREATE (n) | SET n.x = 1)") == P.parse_error{
    "expected an updating clause or ')' in FOREACH",
    30,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_pipe_between_foreach_updates():
  {==}

law rejects_unknown_updating_clause:
  {parse_update_clause_text("MATCH (n)") == P.parse_error{"expected updating clause", 0} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_unknown_updating_clause():
  {==}

law rejects_trailing_query_token:
  {parse_update_clause_text("CREATE (n) RETURN n") == P.parse_error{
    "unexpected token after updating clause",
    11,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_trailing_query_token():
  {==}

law rejects_exhausted_update_fuel:
  {parse_update_clause(
    P.cypher_parse_state{
      [T.cypher_token{T.token_keyword{T.keyword_create{}}, "CREATE", 0}],
      0,
      6,
    },
    0n
  ) == P.parse_error{"update fuel exhausted", 0} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_exhausted_update_fuel():
  {==}

law rejects_lexical_error:
  {parse_update_clause_text("CREATE 'unterminated") == P.parse_error{"unterminated string", 7} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_lexical_error():
  {==}
