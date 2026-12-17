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
#   apply_updating_clauses(clauses, state, params)
#
# CypherUpdateState threads the graph, the ordered row environments, and the
# next deterministic entity-id suffix through every clause. CREATE and MERGE
# instantiate patterns once per row. MERGE gives every match PatternEval
# returns, in its order, each after its ON MATCH SET actions, or else creates
# the pattern and runs its ON CREATE SET actions. SET, REMOVE, and DELETE
# delegate to BasicUpdateEval. FOREACH evaluates its list per row and runs nested updating
# clauses through the same recursion while keeping loop-local bindings out
# of the surrounding row environment.
#
# The recursion (update_go) is structural on the clauses; CREATE and MERGE walk
# the rows in loops of their own. There is no mutual recursion, unsafe code,
# IO, clock access, or mutation.

type CypherUpdateState is Data:
  cypher_update_state{
    db: R.CypherDatabase,
    rows: List<&2, List<&2, R.CypherBinding>>,
    next_id: U32,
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
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  R.eval_bind(
    A.CypherValue,
    List<&2, List<&2, R.CypherBinding>>,
    E.eval(A.expr_list{merge_pattern_props(pattern)}, db, env, params),
    value => Bool.pick(
      R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
      merge_props_have_null(value),
      R.eval_error{R.runtime_semantic_error{"SemanticError", "MergeReadOwnWrites"}},
      P.match_pattern(pattern, db, env, params)
    )
  )

# --- Total state and scope helpers -------------------------------------------

def merge_action_items(
  +on_create: Bool,
  +actions: List<&2, A.CypherMergeAction>
) -> List<&2, A.CypherSetItem>:
  match actions:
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

# --- CREATE and MERGE over the rows ------------------------------------------

def created_then(
  result: R.CypherEval<C.CypherCreateState>,
  next: R.CypherDatabase -> U32 -> List<&2, R.CypherBinding> -> R.CypherEval<CypherUpdateState>
) -> R.CypherEval<CypherUpdateState>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{C.cypher_create_state{db, env, next_id}}:
      next(db, next_id, env)

def merged_then(
  result: R.CypherEval<CypherUpdateState>,
  next: R.CypherDatabase -> U32 -> List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<CypherUpdateState>
) -> R.CypherEval<CypherUpdateState>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{cypher_update_state{db, rows, next_id}}:
      next(db, next_id, rows)

# the database stays reversed while the clause runs (C.create_pattern_reversed);
# acc: the rows done, newest first
def create_rows(
  rows: List<&2, List<&2, R.CypherBinding>>,
  +pattern: A.CypherPattern,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherUpdateState>:
  match rows:
    case Nil{}:
      R.eval_ok{cypher_update_state{C.reverse_database(db), List.reverse(&2, List<&2, R.CypherBinding>, acc), next_id}}
    case env <> remaining:
      created_then(
        C.create_pattern_reversed(pattern, db, env, params, next_id),
        created_db => created_next_id => created_env => create_rows(remaining, pattern, created_db, created_next_id, params, created_env <> acc)
      )

# goes on from the one row an action list ran on
def merge_acted(
  result: R.CypherEval<B.CypherUpdateState>,
  next: R.CypherDatabase -> List<&2, R.CypherBinding> -> R.CypherEval<CypherUpdateState>
) -> R.CypherEval<CypherUpdateState>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{B.cypher_update_state{db, [env]}}:
      next(db, env)
    case R.eval_ok{B.cypher_update_state{_, _}}:
      R.eval_error{R.runtime_transaction_error{"internal MERGE action row error"}}

# A MERGE's rows for one input row (its matches in match order, or the row it
# created), each after its ON MATCH / ON CREATE items ran on it, one row after
# the other; acc: the rows done, newest first
def merge_acted_rows(
  rows: List<&2, List<&2, R.CypherBinding>>,
  +items: List<&2, A.CypherSetItem>,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherUpdateState>:
  match rows:
    case Nil{}:
      R.eval_ok{cypher_update_state{db, acc, next_id}}
    case env <> rest:
      merge_acted(
        B.apply_set_clause(items, B.cypher_update_state{db, [env]}, params),
        acted_db => acted_env => merge_acted_rows(rest, items, acted_db, next_id, params, acted_env <> acc)
      )

def merge_row_matched(
  matches: List<&2, List<&2, R.CypherBinding>>,
  +env: List<&2, R.CypherBinding>,
  +pattern: A.CypherPattern,
  +actions: List<&2, A.CypherMergeAction>,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherUpdateState>:
  match matches:
    case Nil{}:
      created_then(
        C.create_pattern(pattern, db, env, params, next_id),
        created_db => created_next_id => created_env => merge_acted_rows([created_env], merge_action_items(True{}, actions), created_db, created_next_id, params, acc)
      )
    case matched_env <> rest_matches:
      merge_acted_rows(matched_env <> rest_matches, merge_action_items(False{}, actions), db, next_id, params, acc)

# acc: the rows done, newest first
def merge_rows(
  rows: List<&2, List<&2, R.CypherBinding>>,
  +pattern: A.CypherPattern,
  +actions: List<&2, A.CypherMergeAction>,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherUpdateState>:
  match rows:
    case Nil{}:
      R.eval_ok{cypher_update_state{db, List.reverse(&2, List<&2, R.CypherBinding>, acc), next_id}}
    case +env <> remaining:
      merged_then(
        R.eval_bind(
          List<&2, List<&2, R.CypherBinding>>,
          CypherUpdateState,
          merge_match_pattern(pattern, db, env, params),
          matches => merge_row_matched(matches, env, pattern, actions, db, next_id, params, acc)
        ),
        merged_db => merged_next_id => merged_acc => merge_rows(remaining, pattern, actions, merged_db, merged_next_id, params, merged_acc)
      )

# --- The clauses --------------------------------------------------------------

def basic_state(result: R.CypherEval<B.CypherUpdateState>, next_id: U32) -> R.CypherEval<CypherUpdateState>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{B.cypher_update_state{db, rows}}:
      R.eval_ok{cypher_update_state{db, rows, next_id}}

def foreach_list(result: R.CypherEval<A.CypherValue>) -> R.CypherEval<List<&2, A.CypherValue>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_list{items}}:
      R.eval_ok{items}
    case R.eval_ok{actual}:
      R.eval_error{R.runtime_type_error{"list", R.value_type(actual)}}

# goes on from the one row a FOREACH body ran on
def foreach_row(
  result: R.CypherEval<CypherUpdateState>,
  next: R.CypherDatabase -> U32 -> List<&2, R.CypherBinding> -> R.CypherEval<CypherUpdateState>
) -> R.CypherEval<CypherUpdateState>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{cypher_update_state{db, [env], next_id}}:
      next(db, next_id, env)
    case R.eval_ok{cypher_update_state{_, _, _}}:
      R.eval_error{R.runtime_transaction_error{"internal FOREACH row error"}}

type CypherUpdateMode is Data:
  # run the clauses
  update_run{state: CypherUpdateState}
  # the first clause, a FOREACH, over the rows left; acc: the rows done, newest first
  update_foreach_rows{db: R.CypherDatabase, next_id: U32, acc: List<&2, List<&2, R.CypherBinding>>}
  # its body for the items left of one row; scope: the row as it was
  update_foreach_items{scope: List<&2, R.CypherBinding>, env: List<&2, R.CypherBinding>, db: R.CypherDatabase, next_id: U32}

# The clauses in order, a structural recursion read left to right (clauses,
# turn, rows, items): going on, and running a FOREACH's body, are calls on
# fewer clauses. A FOREACH is entered by a call with turn 0n (turn shrinks from
# 1n) holding the rows; each row and each item of its list is then a tail call
# with fewer of them. Every other call passes turn 1n and no rows or items.
def update_go(
  clauses: List<&2, A.CypherUpdatingClause>,
  +turn: Nat,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  items: List<&2, A.CypherValue>,
  mode: CypherUpdateMode,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateState>:
  match clauses turn rows items mode:
    case Nil{} _ _ _ update_run{state}:
      R.eval_ok{state}
    case A.clause_create{pattern} <> rest _ _ _ update_run{cypher_update_state{db, state_rows, next_id}}:
      R.eval_bind(
        CypherUpdateState,
        CypherUpdateState,
        create_rows(state_rows, pattern, C.reverse_database(db), next_id, params, Nil{}),
        next => update_go(rest, 1n, Nil{}, Nil{}, update_run{next}, params)
      )
    case A.clause_merge{pattern, actions} <> rest _ _ _ update_run{cypher_update_state{db, state_rows, next_id}}:
      R.eval_bind(
        CypherUpdateState,
        CypherUpdateState,
        merge_rows(state_rows, pattern, actions, db, next_id, params, Nil{}),
        next => update_go(rest, 1n, Nil{}, Nil{}, update_run{next}, params)
      )
    case A.clause_set{set_items} <> rest _ _ _ update_run{cypher_update_state{db, state_rows, next_id}}:
      R.eval_bind(
        CypherUpdateState,
        CypherUpdateState,
        basic_state(B.apply_set_clause(set_items, B.cypher_update_state{db, state_rows}, params), next_id),
        next => update_go(rest, 1n, Nil{}, Nil{}, update_run{next}, params)
      )
    case A.clause_remove{remove_items} <> rest _ _ _ update_run{cypher_update_state{db, state_rows, next_id}}:
      R.eval_bind(
        CypherUpdateState,
        CypherUpdateState,
        basic_state(B.apply_remove_clause(remove_items, B.cypher_update_state{db, state_rows}, params), next_id),
        next => update_go(rest, 1n, Nil{}, Nil{}, update_run{next}, params)
      )
    case A.clause_delete{detach, expressions} <> rest _ _ _ update_run{cypher_update_state{db, state_rows, next_id}}:
      R.eval_bind(
        CypherUpdateState,
        CypherUpdateState,
        basic_state(B.apply_delete_clause(detach, expressions, B.cypher_update_state{db, state_rows}, params), next_id),
        next => update_go(rest, 1n, Nil{}, Nil{}, update_run{next}, params)
      )
    case A.clause_foreach{variable, list, updates} <> rest 1n+left _ _ update_run{cypher_update_state{db, state_rows, next_id}}:
      update_go(A.clause_foreach{variable, list, updates} <> rest, left, state_rows, Nil{}, update_foreach_rows{db, next_id, Nil{}}, params)

    case A.clause_foreach{_, _, _} <> rest _ Nil{} _ update_foreach_rows{db, next_id, acc}:
      update_go(rest, 1n, Nil{}, Nil{}, update_run{cypher_update_state{db, List.reverse(&2, List<&2, R.CypherBinding>, acc), next_id}}, params)
    case A.clause_foreach{+variable, +list, +updates} <> +rest _ +env <> +remaining _ update_foreach_rows{+db, +next_id, +acc}:
      R.eval_bind(
        List<&2, A.CypherValue>,
        CypherUpdateState,
        foreach_list(E.eval(list, db, env, params)),
        values => foreach_row(
          update_go(A.clause_foreach{variable, list, updates} <> rest, turn, remaining, values, update_foreach_items{env, env, db, next_id}, params),
          row_db => row_next_id => row_env => update_go(
            A.clause_foreach{variable, list, updates} <> rest,
            turn,
            remaining,
            Nil{},
            update_foreach_rows{row_db, row_next_id, row_env <> acc},
            params
          )
        )
      )
    case A.clause_foreach{_, _, _} <> _ _ _ Nil{} update_foreach_items{_, env, db, next_id}:
      R.eval_ok{cypher_update_state{db, [env], next_id}}
    case A.clause_foreach{+variable, +list, +updates} <> +rest _ _ item <> +remaining update_foreach_items{+scope, env, db, next_id}:
      foreach_row(
        update_go(updates, 1n, Nil{}, Nil{}, update_run{cypher_update_state{db, [R.env_set(variable, item, env)], next_id}}, params),
        item_db => item_next_id => item_env => update_go(
          A.clause_foreach{variable, list, updates} <> rest,
          turn,
          rows,
          remaining,
          update_foreach_items{scope, restore_loop_variable(variable, restore_scope(item_env, scope), scope), item_db, item_next_id},
          params
        )
      )
    # no other call is made
    case _ _ _ _ _:
      R.eval_error{R.runtime_transaction_error{"internal updating clause error"}}

def apply_updating_clauses(
  clauses: List<&2, A.CypherUpdatingClause>,
  state: CypherUpdateState,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateState>:
  update_go(clauses, 1n, Nil{}, Nil{}, update_run{state}, params)
