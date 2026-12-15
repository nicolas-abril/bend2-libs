import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as P
import ./PatternCreate.bend as C
import ./BasicUpdateEval.bend as B

# Complete immutable openCypher updating-clause sequencing.
#
# Public entry points:
#   apply_updating_clause(clause, state, params, fuel)
#   apply_updating_clauses(clauses, state, params, fuel)
#
# CypherUpdateState threads the graph, the ordered row environments, and the
# next deterministic entity-id suffix through every clause. CREATE and MERGE
# instantiate patterns once per row. MERGE selects the first match returned by
# PatternEval, otherwise it creates the pattern, then runs only the matching ON
# CREATE/ON MATCH SET actions. SET, REMOVE, and DELETE delegate to
# BasicUpdateEval. FOREACH evaluates its list per row and runs nested updating
# clauses through this same state machine while keeping loop-local bindings out
# of the surrounding row environment.
#
# All evaluator recursion goes through the single fuel-first update_go machine.
# There is no mutual recursion, unsafe code, IO, clock access, or mutation.

type CypherUpdateState is Data:
  cypher_update_state{
    db: R.CypherDatabase,
    rows: List<&2, List<&2, R.CypherBinding>>,
    next_id: U32,
  }

type CypherUpdateMode is Data:
  update_clauses_mode{
    clauses: List<&2, A.CypherUpdatingClause>,
    state: CypherUpdateState,
  }
  update_create_rows_mode{
    pattern: A.CypherPattern,
    rows: List<&2, List<&2, R.CypherBinding>>,
    db: R.CypherDatabase,
    next_id: U32,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_create_row_after{
    result: R.CypherEval<C.CypherCreateState>,
    pattern: A.CypherPattern,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_merge_rows_mode{
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    db: R.CypherDatabase,
    next_id: U32,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_merge_match_after{
    result: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
    pattern: A.CypherPattern,
    env: List<&2, R.CypherBinding>,
    actions: List<&2, A.CypherMergeAction>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    db: R.CypherDatabase,
    next_id: U32,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_merge_create_after{
    result: R.CypherEval<C.CypherCreateState>,
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_merge_actions_mode{
    items: List<&2, A.CypherSetItem>,
    env: List<&2, R.CypherBinding>,
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
    db: R.CypherDatabase,
    next_id: U32,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_merge_actions_after{
    result: R.CypherEval<B.CypherUpdateState>,
    pattern: A.CypherPattern,
    actions: List<&2, A.CypherMergeAction>,
    next_id: U32,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_basic_after{
    result: R.CypherEval<B.CypherUpdateState>,
    next_id: U32,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_foreach_rows_mode{
    variable: String,
    list: A.CypherExpr,
    updates: List<&2, A.CypherUpdatingClause>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    db: R.CypherDatabase,
    next_id: U32,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_foreach_list_after{
    result: R.CypherEval<A.CypherValue>,
    variable: String,
    list: A.CypherExpr,
    updates: List<&2, A.CypherUpdatingClause>,
    env: List<&2, R.CypherBinding>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    db: R.CypherDatabase,
    next_id: U32,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_foreach_items_mode{
    variable: String,
    list: A.CypherExpr,
    updates: List<&2, A.CypherUpdatingClause>,
    items: List<&2, A.CypherValue>,
    scope: List<&2, R.CypherBinding>,
    row_env: List<&2, R.CypherBinding>,
    db: R.CypherDatabase,
    next_id: U32,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }
  update_foreach_item_after{
    result: R.CypherEval<CypherUpdateState>,
    variable: String,
    list: A.CypherExpr,
    updates: List<&2, A.CypherUpdatingClause>,
    items: List<&2, A.CypherValue>,
    scope: List<&2, R.CypherBinding>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
    rest: List<&2, A.CypherUpdatingClause>,
  }

# --- MERGE property maps ------------------------------------------------------

def merge_segments_props(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, A.CypherExpr>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, rel_props, _}, A.cypher_node_pattern{_, _, node_props, _}} <> rest:
      List.append(&2, A.CypherExpr, A.maybe_list(rel_props), List.append(&2, A.CypherExpr, A.maybe_list(node_props), merge_segments_props(rest)))

def merge_parts_props(parts: List<&2, A.CypherPatternPart>) -> List<&2, A.CypherExpr>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{_, _, props, _}, segments}} <> rest:
      List.append(&2, A.CypherExpr, A.maybe_list(props), List.append(&2, A.CypherExpr, merge_segments_props(segments), merge_parts_props(rest)))
    case A.pattern_part_named{_, A.cypher_pattern_chain{A.cypher_node_pattern{_, _, props, _}, segments}} <> rest:
      List.append(&2, A.CypherExpr, A.maybe_list(props), List.append(&2, A.CypherExpr, merge_segments_props(segments), merge_parts_props(rest)))
    case A.pattern_part_shortest{_, _, A.cypher_pattern_chain{A.cypher_node_pattern{_, _, props, _}, segments}} <> rest:
      List.append(&2, A.CypherExpr, A.maybe_list(props), List.append(&2, A.CypherExpr, merge_segments_props(segments), merge_parts_props(rest)))

def merge_pattern_props(+pattern: A.CypherPattern) -> List<&2, A.CypherExpr>:
  match pattern:
    case A.cypher_pattern{parts}:
      merge_parts_props(parts)

def merge_maps_have_null(values: List<&2, A.CypherValue>) -> Bool:
  match values:
    case Nil{}:
      False{}
    case A.cypher_map{entries} <> rest:
      Bool.or(E.cmp_map_has_null(entries), merge_maps_have_null(rest))
    case _ <> rest:
      merge_maps_have_null(rest)

def merge_props_have_null(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_list{values}:
      merge_maps_have_null(values)
    case _:
      False{}

# MERGE cannot match or create a property whose value is null.
def merge_match_pattern(
  +pattern: A.CypherPattern,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  R.eval_bind(
    A.CypherValue,
    List<&2, List<&2, R.CypherBinding>>,
    E.eval(A.expr_list{merge_pattern_props(pattern)}, db, env, params, fuel),
    value => Bool.pick(
      R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
      merge_props_have_null(value),
      R.eval_error{R.runtime_semantic_error{"SemanticError", "MergeReadOwnWrites"}},
      P.match_pattern(pattern, db, env, params, fuel)
    )
  )

# --- Total state and scope helpers -------------------------------------------

def list_is_empty(
  ~A: Data,
  +items: List<&2, A>
) -> Bool:
  match items:
    case Nil{}:
      True{}
    case _:
      False{}

def merge_action_items(
  +on_create: Bool,
  +actions: List<&2, A.CypherMergeAction>
) -> List<&2, A.CypherSetItem>:  match actions:
    case Nil{}:
      Nil{}
    case A.merge_on_create{items} <> rest:
      List.append(&2, A.CypherSetItem, Bool.pick(List<&2, A.CypherSetItem>, on_create, items, Nil{}), merge_action_items(on_create, rest))
    case A.merge_on_match{items} <> rest:
      List.append(&2, A.CypherSetItem, Bool.pick(List<&2, A.CypherSetItem>, on_create, Nil{}, items), merge_action_items(on_create, rest))

def restore_scope_go(
  +result: List<&2, R.CypherBinding>,
  +scope: List<&2, R.CypherBinding>,
  +acc: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match scope:
    case Nil{}:
      List.reverse(&2, R.CypherBinding, acc)
    case R.cypher_binding{name, original} <> rest:
      +selected = R.runtime_maybe_fold(
        A.CypherValue,
        A.CypherValue,
        R.env_get(name, result),
        original,
        current => current
      )
      restore_scope_go(result, rest, R.cypher_binding{name, selected} <> acc)

def restore_scope(
  +result: List<&2, R.CypherBinding>,
  +scope: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  restore_scope_go(result, scope, Nil{})

def restore_loop_variable_go(
  +variable: String,
  +original: A.CypherValue,
  +env: List<&2, R.CypherBinding>,
  +acc: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match env:
    case Nil{}:
      List.reverse(&2, R.CypherBinding, acc)
    case R.cypher_binding{name, value} <> rest:
      +selected = Bool.pick(
        A.CypherValue,
        String.eq(variable, name),
        original,
        value
      )
      restore_loop_variable_go(variable, original, rest, R.cypher_binding{name, selected} <> acc)

def restore_loop_variable(
  +variable: String,
  +env: List<&2, R.CypherBinding>,
  +scope: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  R.runtime_maybe_fold(
    A.CypherValue,
    List<&2, R.CypherBinding>,
    R.env_get(variable, scope),
    env,
    original => restore_loop_variable_go(variable, original, env, Nil{})
  )

# --- Single fuel-first updating state machine --------------------------------

def update_go(
  +fuel: Nat,
  +params: List<&2, R.CypherBinding>,
  +mode: CypherUpdateMode
) -> R.CypherEval<CypherUpdateState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match mode:
        case update_clauses_mode{clauses, state}:
          match clauses:
            case Nil{}:
              R.eval_ok{state}
            case clause <> rest:
              match clause:
                case A.clause_create{pattern}:
                  match state:
                    case cypher_update_state{db, rows, next_id}:
                      update_go(next_fuel, params, update_create_rows_mode{pattern, rows, C.reverse_database(db), next_id, Nil{}, rest})

                case A.clause_merge{pattern, actions}:
                  match state:
                    case cypher_update_state{db, rows, next_id}:
                      update_go(next_fuel, params, update_merge_rows_mode{pattern, actions, rows, db, next_id, Nil{}, rest})

                case A.clause_set{items}:
                  match state:
                    case cypher_update_state{db, rows, next_id}:
                      update_go(next_fuel, params, update_basic_after{
                        B.apply_set_clause(items, B.cypher_update_state{db, rows}, params, next_fuel),
                        next_id,
                        rest,
                      })

                case A.clause_remove{items}:
                  match state:
                    case cypher_update_state{db, rows, next_id}:
                      update_go(next_fuel, params, update_basic_after{
                        B.apply_remove_clause(items, B.cypher_update_state{db, rows}, params, next_fuel),
                        next_id,
                        rest,
                      })

                case A.clause_delete{detach, expressions}:
                  match state:
                    case cypher_update_state{db, rows, next_id}:
                      update_go(next_fuel, params, update_basic_after{
                        B.apply_delete_clause(detach, expressions, B.cypher_update_state{db, rows}, params, next_fuel),
                        next_id,
                        rest,
                      })

                case A.clause_foreach{variable, list, updates}:
                  match state:
                    case cypher_update_state{db, rows, next_id}:
                      update_go(next_fuel, params, update_foreach_rows_mode{variable, list, updates, rows, db, next_id, Nil{}, rest})

        # the database stays reversed while the clause runs (C.create_pattern_reversed)
        case update_create_rows_mode{pattern, rows, db, next_id, acc, rest}:
          match rows:
            case Nil{}:
              +state : CypherUpdateState = cypher_update_state{C.reverse_database(db), List.reverse(&2, List<&2, R.CypherBinding>, acc), next_id}
              update_go(next_fuel, params, update_clauses_mode{rest, state})
            case env <> remaining:
              update_go(next_fuel, params, update_create_row_after{
                C.create_pattern_reversed(pattern, db, env, params, next_fuel, next_id),
                pattern,
                remaining,
                acc,
                rest,
              })

        case update_create_row_after{result, pattern, rows, acc, rest}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{C.cypher_create_state{db, env, next_id}}:
              update_go(next_fuel, params, update_create_rows_mode{pattern, rows, db, next_id, env <> acc, rest})

        case update_merge_rows_mode{pattern, actions, rows, db, next_id, acc, rest}:
          match rows:
            case Nil{}:
              +state : CypherUpdateState = cypher_update_state{db, List.reverse(&2, List<&2, R.CypherBinding>, acc), next_id}
              update_go(next_fuel, params, update_clauses_mode{rest, state})
            case env <> remaining:
              update_go(next_fuel, params, update_merge_match_after{
                merge_match_pattern(pattern, db, env, params, next_fuel),
                pattern,
                env,
                actions,
                remaining,
                db,
                next_id,
                acc,
                rest,
              })

        case update_merge_match_after{result, pattern, env, actions, rows, db, next_id, acc, rest}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{Nil{}}:
              update_go(next_fuel, params, update_merge_create_after{
                C.create_pattern(pattern, db, env, params, next_fuel, next_id),
                pattern,
                actions,
                rows,
                acc,
                rest,
              })
            case R.eval_ok{matched_env <> rest_matches}:
              +items = merge_action_items(False{}, actions)
              update_go(next_fuel, params, Bool.pick(CypherUpdateMode, list_is_empty(A.CypherSetItem, items), update_merge_rows_mode{
                    pattern,
                    actions,
                    rows,
                    db,
                    next_id,
                    List.append(&2, List<&2, R.CypherBinding>, acc, matched_env <> rest_matches),
                    rest,
                  }, update_merge_actions_mode{items, matched_env, pattern, actions, db, next_id, rows, acc, rest}))

        case update_merge_create_after{result, pattern, actions, rows, acc, rest}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{C.cypher_create_state{db, env, next_id}}:
              +items = merge_action_items(True{}, actions)
              update_go(next_fuel, params, Bool.pick(CypherUpdateMode, list_is_empty(A.CypherSetItem, items), update_merge_rows_mode{pattern, actions, rows, db, next_id, env <> acc, rest}, update_merge_actions_mode{items, env, pattern, actions, db, next_id, rows, acc, rest}))

        case update_merge_actions_mode{items, env, pattern, actions, db, next_id, rows, acc, rest}:
          update_go(next_fuel, params, update_merge_actions_after{
            B.apply_set_clause(items, B.cypher_update_state{db, [env]}, params, next_fuel),
            pattern,
            actions,
            next_id,
            rows,
            acc,
            rest,
          })

        case update_merge_actions_after{result, pattern, actions, next_id, rows, acc, rest}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{B.cypher_update_state{db, [env]}}:
              update_go(next_fuel, params, update_merge_rows_mode{pattern, actions, rows, db, next_id, env <> acc, rest})
            case R.eval_ok{B.cypher_update_state{_, _}}:
              R.eval_error{R.runtime_transaction_error{"internal MERGE action row error"}}

        case update_basic_after{result, next_id, rest}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{B.cypher_update_state{db, rows}}:
              +state : CypherUpdateState = cypher_update_state{db, rows, next_id}
              update_go(next_fuel, params, update_clauses_mode{rest, state})

        case update_foreach_rows_mode{variable, list, updates, rows, db, next_id, acc, rest}:
          match rows:
            case Nil{}:
              +state : CypherUpdateState = cypher_update_state{db, List.reverse(&2, List<&2, R.CypherBinding>, acc), next_id}
              update_go(next_fuel, params, update_clauses_mode{rest, state})
            case env <> remaining:
              update_go(next_fuel, params, update_foreach_list_after{
                E.eval(list, db, env, params, next_fuel),
                variable,
                list,
                updates,
                env,
                remaining,
                db,
                next_id,
                acc,
                rest,
              })

        case update_foreach_list_after{result, variable, list, updates, env, rows, db, next_id, acc, rest}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{A.cypher_list{items}}:
              update_go(next_fuel, params, update_foreach_items_mode{
                variable,
                list,
                updates,
                items,
                env,
                env,
                db,
                next_id,
                rows,
                acc,
                rest,
              })
            case R.eval_ok{actual}:
              R.eval_error{R.runtime_type_error{"list", R.value_type(actual)}}

        case update_foreach_items_mode{variable, list, updates, items, scope, row_env, db, next_id, rows, acc, rest}:
          match items:
            case Nil{}:
              update_go(next_fuel, params, update_foreach_rows_mode{variable, list, updates, rows, db, next_id, row_env <> acc, rest})
            case item <> remaining:
              +bound_env = R.env_set(variable, item, row_env)
              +nested_state : CypherUpdateState = cypher_update_state{db, [bound_env], next_id}
              update_go(next_fuel, params, update_foreach_item_after{
                update_go(next_fuel, params, update_clauses_mode{updates, nested_state}),
                variable,
                list,
                updates,
                remaining,
                scope,
                rows,
                acc,
                rest,
              })

        case update_foreach_item_after{result, variable, list, updates, items, scope, rows, acc, rest}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{cypher_update_state{db, [env], next_id}}:
              +scoped_env = restore_scope(env, scope)
              +restored_env = restore_loop_variable(variable, scoped_env, scope)
              update_go(next_fuel, params, update_foreach_items_mode{
                variable,
                list,
                updates,
                items,
                scope,
                restored_env,
                db,
                next_id,
                rows,
                acc,
                rest,
              })
            case R.eval_ok{cypher_update_state{_, _, _}}:
              R.eval_error{R.runtime_transaction_error{"internal FOREACH row error"}}

def apply_updating_clauses(
  clauses: List<&2, A.CypherUpdatingClause>,
  state: CypherUpdateState,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<CypherUpdateState>:
  update_go(fuel, params, update_clauses_mode{clauses, state})
