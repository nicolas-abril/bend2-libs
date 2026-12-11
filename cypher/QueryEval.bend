import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./ProjectionEval.bend as PRJ
import ./ProcedureEval.bend as PR
import ./PatternExprEval.bend as PX
import ./UpdateEval.bend as UE
import ./Tokens.bend as T
import ./Parser.bend as P
import ./QueryParser.bend as QP

# Read/update query evaluation over immutable rows and graph state.

type CypherQueryState is Data:
  cypher_query_state{db: R.CypherDatabase, rows: List<&2, List<&2, R.CypherBinding>>}

type CypherQueryResult is Data:
  cypher_query_result{
    db: R.CypherDatabase,
    columns: List<&2, String>,
    rows: List<&2, PRJ.CypherProjectedRow>,
  }

def default_query_fuel() -> Nat:
  1073741824n

def projected_row_env(row: PRJ.CypherProjectedRow) -> List<&2, R.CypherBinding>:
  match row:
    case PRJ.cypher_projected_row{env, _, _}:
      env

def projected_row_values(row: PRJ.CypherProjectedRow) -> List<&2, A.CypherValue>:
  match row:
    case PRJ.cypher_projected_row{_, _, values}:
      values

def projection_result_rows(
  result: PRJ.CypherProjectionResult
) -> List<&2, PRJ.CypherProjectedRow>:
  match result:
    case PRJ.cypher_projection_result{_, rows}:
      rows

def projection_result_columns(
  result: PRJ.CypherProjectionResult
) -> List<&2, String>:
  match result:
    case PRJ.cypher_projection_result{columns, _}:
      columns

def query_result_db(result: CypherQueryResult) -> R.CypherDatabase:
  match result:
    case cypher_query_result{db, _, _}:
      db

def query_result_columns(result: CypherQueryResult) -> List<&2, String>:
  match result:
    case cypher_query_result{_, columns, _}:
      columns

def query_result_rows(result: CypherQueryResult) -> List<&2, PRJ.CypherProjectedRow>:
  match result:
    case cypher_query_result{_, _, rows}:
      rows

def optional_outputs(
  outputs: List<&2, List<&2, R.CypherBinding>>,
  fallback: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match outputs:
    case Nil{}:
      fallback
    case _:
      outputs

def node_pattern_names(node: A.CypherNodePattern) -> List<&2, String>:
  match node:
    case A.cypher_node_pattern{variable, _, _, _}:
      match variable:
        case Some{name}:
          [name]
        case None{}:
          Nil{}

def relationship_pattern_names(relationship: A.CypherRelationshipPattern) -> List<&2, String>:
  match relationship:
    case A.cypher_relationship_pattern{_, variable, _, _, _, _}:
      match variable:
        case Some{name}:
          [name]
        case None{}:
          Nil{}

def segment_names_go(
  segments: List<&2, A.CypherRelationshipSegment>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match segments:
    case Nil{}:
      List.reverse(&2, String, acc)
    case A.cypher_relationship_segment{relationship, node} <> rest:
      segment_names_go(
        rest,
        List.append(
          &2,
          String,
          node_pattern_names(node),
          List.append(&2, String, relationship_pattern_names(relationship), acc)
        )
      )

def chain_names(chain: A.CypherPatternChain) -> List<&2, String>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      List.append(&2, String, node_pattern_names(start), segment_names_go(segments, Nil{}))

def part_names(part: A.CypherPatternPart) -> List<&2, String>:
  match part:
    case A.pattern_part_anonymous{chain}:
      chain_names(chain)
    case A.pattern_part_named{variable, chain}:
      variable <> chain_names(chain)

def pattern_names_go(
  parts: List<&2, A.CypherPatternPart>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match parts:
    case Nil{}:
      List.reverse(&2, String, acc)
    case part <> rest:
      pattern_names_go(rest, List.append(&2, String, part_names(part), acc))

def pattern_names(pattern: A.CypherPattern) -> List<&2, String>:
  match pattern:
    case A.cypher_pattern{parts}:
      pattern_names_go(parts, Nil{})

def bind_null_name_result(
  result: Maybe<&2, A.CypherValue>,
  +name: String,
  +env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match result:
    case Some{_}:
      env
    case None{}:
      R.env_set(name, A.cypher_null{}, env)

def bind_null_name(
  +name: String,
  +env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  bind_null_name_result(R.env_get(name, env), name, env)

def null_names_go(
  names: List<&2, String>,
  +env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match names:
    case Nil{}:
      env
    case name <> rest:
      null_names_go(rest, bind_null_name(name, env))

def null_pattern_bindings(
  pattern: A.CypherPattern,
  env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  null_names_go(pattern_names(pattern), env)

def predicate_is_true(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_bool{True{}}:
      True{}
    case _:
      False{}

type CypherWhereMode is Data:
  where_rows_mode{
    where_expr: Maybe<&2, A.CypherExpr>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
  }
  where_env_mode{
    where_expr: Maybe<&2, A.CypherExpr>,
    env: List<&2, R.CypherBinding>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    acc: List<&2, List<&2, R.CypherBinding>>,
  }

def filter_where_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> List<&2, T.CypherToken> -> List<&2, R.CypherBinding> -> R.CypherEval<A.CypherValue>,
  +fuel: Nat,
  mode: CypherWhereMode,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match mode:
        case where_rows_mode{+where_expr, rows, acc}:
          match rows:
            case Nil{}:
              R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
            case env <> rest:
              filter_where_go(~hook,
                next_fuel,
                where_env_mode{where_expr, env, rest, acc},
                db,
                params
              )
        case where_env_mode{+where_expr, +env, +rows, +acc}:
          match where_expr:
            case None{}:
              filter_where_go(~hook,
                next_fuel,
                where_rows_mode{where_expr, rows, env <> acc},
                db,
                params
              )
            case Some{expr}:
              E.eval_fold(
                A.CypherValue,
                R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                PX.eval_expression_with(~hook, PX.predicate_patterns(expr), db, env, params, next_fuel),
                error => R.eval_error{error},
                value =>
                  Bool.pick(
                    R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                    predicate_is_true(value),
                    filter_where_go(~hook,
                      next_fuel,
                      where_rows_mode{where_expr, rows, env <> acc},
                      db,
                      params
                    ),
                    filter_where_go(~hook,
                      next_fuel,
                      where_rows_mode{where_expr, rows, acc},
                      db,
                      params
                    )
                  )
              )

def filter_where_rows_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> List<&2, T.CypherToken> -> List<&2, R.CypherBinding> -> R.CypherEval<A.CypherValue>,
  +fuel: Nat,
  where_expr: Maybe<&2, A.CypherExpr>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  filter_where_go(~hook, fuel, where_rows_mode{where_expr, rows, acc}, db, params)

# MATCH with its WHERE, row by row: an OPTIONAL MATCH whose matches the WHERE
# removes still yields its row, with the pattern's new variables null.
def rows_is_empty_q(rows: List<&2, List<&2, R.CypherBinding>>) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case _:
      False{}

def match_rows_where_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> List<&2, T.CypherToken> -> List<&2, R.CypherBinding> -> R.CypherEval<A.CypherValue>,
  +fuel: Nat,
  +pattern: A.CypherPattern,
  +where_expr: Maybe<&2, A.CypherExpr>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +optional: Bool,
  +mandatory: Bool,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
        case +env <> +rest:
          E.eval_fold(
            List<&2, List<&2, R.CypherBinding>>,
            R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
            PE.match_pattern(pattern, db, env, params, next_fuel),
            error => R.eval_error{error},
            outputs =>
              E.eval_fold(
                List<&2, List<&2, R.CypherBinding>>,
                R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                filter_where_rows_go(~hook, next_fuel, where_expr, outputs, db, params, Nil{}),
                error => R.eval_error{error},
                +filtered =>
                  +selected = Bool.pick(
                    List<&2, List<&2, R.CypherBinding>>,
                    optional,
                    optional_outputs(filtered, [null_pattern_bindings(pattern, env)]),
                    filtered
                  )
                  # MANDATORY MATCH: a row without a match fails the query
                  Bool.pick(
                    R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                    Bool.and(mandatory, rows_is_empty_q(filtered)),
                    R.eval_error{R.runtime_semantic_error{"EntityNotFound", "MandatoryMatchFailed"}},
                  match_rows_where_go(~hook,
                    next_fuel,
                    pattern,
                    where_expr,
                    rest,
                    optional,
                    mandatory,
                    db,
                    params,
                    List.reverse.go(&2, List<&2, R.CypherBinding>, selected, acc)
                  )
                  )
              )
          )

def bind_unwind_items_go(
  +variable: String,
  items: List<&2, A.CypherValue>,
  +env: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match items:
    case Nil{}:
      List.reverse(&2, List<&2, R.CypherBinding>, acc)
    case item <> rest:
      bind_unwind_items_go(variable, rest, env, R.env_set(variable, item, env) <> acc)

def bind_unwind_items(
  variable: String,
  items: List<&2, A.CypherValue>,
  env: List<&2, R.CypherBinding>
) -> List<&2, List<&2, R.CypherBinding>>:
  bind_unwind_items_go(variable, items, env, Nil{})

def unwind_value_rows(
  variable: String,
  value: A.CypherValue,
  env: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match value:
    case A.cypher_list{items}:
      R.eval_ok{bind_unwind_items(variable, items, env)}
    # null unwinds to no rows; any other single value to one row
    case A.cypher_null{}:
      R.eval_ok{Nil{}}
    case _:
      R.eval_ok{bind_unwind_items(variable, [value], env)}

# --- Row caps: an UNWIND followed by a pass-through WITH ... LIMIT n -----------
# Such a WITH (no DISTINCT, WHERE, ORDER BY or aggregation: every item a variable,
# SKIP and LIMIT integer literals) reads only the first SKIP + LIMIT rows, so the
# UNWIND makes only those (a range(...) is generated only that far).

def literal_count(e: Maybe<&2, A.CypherExpr>) -> Maybe<&2, Nat>:
  match e:
    case None{}:
      Some{0n}
    case Some{A.expr_literal{A.cypher_integer{n}}}:
      Some{U32.to_nat(n)}
    case _:
      None{}

def limit_count(e: Maybe<&2, A.CypherExpr>) -> Maybe<&2, Nat>:
  match e:
    case Some{A.expr_literal{A.cypher_integer{n}}}:
      Some{U32.to_nat(n)}
    case _:
      None{}

def add_counts(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match a b:
    case Some{x} Some{y}:
      Some{Nat.add(x, y)}
    case _ _:
      None{}

def items_pass_through(items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}:
      True{}
    case A.cypher_return_item{A.expr_variable{_}, _, _} <> rest:
      items_pass_through(rest)
    case _:
      False{}

def projection_row_cap(projection: A.CypherProjection) -> Maybe<&2, Nat>:
  match projection:
    case A.cypher_projection{False{}, items, None{}, Nil{}, skip, limit}:
      Bool.pick(Maybe<&2, Nat>, items_pass_through(items), add_counts(literal_count(skip), limit_count(limit)), None{})
    case _:
      None{}

def unwind_cap(clauses: List<&2, A.CypherQueryClause>) -> Maybe<&2, Nat>:
  match clauses:
    case A.clause_reading{A.clause_with{projection}} <> _:
      projection_row_cap(projection)
    case _:
      None{}

def take_cap(cap: Maybe<&2, Nat>, rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match cap:
    case None{}:
      rows
    case Some{n}:
      List.take(&2, List<&2, R.CypherBinding>, rows, n)

def range_capped_list(+values: A.CypherValue, cap: Nat) -> R.CypherEval<A.CypherValue>:
  match values:
    case A.cypher_list{items}:
      E.range_value_capped(items, cap)
    case _:
      R.eval_error{R.runtime_type_error{"list", R.value_type(values)}}

# a match, not Bool.pick: only the chosen branch is evaluated (an uncapped range never is)
def unwind_value_capped.go(
  is_range: Bool,
  +expression: A.CypherExpr,
  cap: Nat,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match is_range:
    case True{}:
      match expression:
        case A.expr_function{_, args, _}:
          E.eval_fold(
            A.CypherValue,
            R.CypherEval<A.CypherValue>,
            E.eval(A.expr_list{args}, db, env, params, fuel),
            error => R.eval_error{error},
            values => range_capped_list(values, cap)
          )
        case _:
          E.eval(expression, db, env, params, fuel)
    case False{}:
      E.eval(expression, db, env, params, fuel)

def unwind_is_range(expression: A.CypherExpr) -> Bool:
  match expression:
    case A.expr_function{name, _, distinct}:
      Bool.and(E.is_range_name(name), Bool.not(distinct))
    case _:
      False{}

def unwind_value_capped(
  +expression: A.CypherExpr,
  cap: Nat,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  unwind_value_capped.go(unwind_is_range(expression), expression, cap, db, env, params, fuel)

def unwind_value(
  +expression: A.CypherExpr,
  cap: Maybe<&2, Nat>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match cap:
    case None{}:
      E.eval(expression, db, env, params, fuel)
    case Some{n}:
      unwind_value_capped(expression, n, db, env, params, fuel)

def unwind_rows_go(
  +fuel: Nat,
  +expression: A.CypherExpr,
  +variable: String,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>,
  +cap: Maybe<&2, Nat>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{take_cap(cap, List.reverse(&2, List<&2, R.CypherBinding>, acc))}
        case +env <> +rest:
          E.eval_fold(
            A.CypherValue,
            R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
            unwind_value(expression, cap, db, env, params, next_fuel),
            error => R.eval_error{error},
            value =>
              E.eval_fold(
                List<&2, List<&2, R.CypherBinding>>,
                R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                unwind_value_rows(variable, value, env),
                error => R.eval_error{error},
                unwound => unwind_rows_go(
                  next_fuel,
                  expression,
                  variable,
                  rest,
                  db,
                  params,
                  List.reverse.go(&2, List<&2, R.CypherBinding>, unwound, acc),
                  cap
                )
              )
          )

def eval_reading_clause(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> List<&2, T.CypherToken> -> List<&2, R.CypherBinding> -> R.CypherEval<A.CypherValue>,
  +fuel: Nat,
  clause: A.CypherReadingClause,
  cap: Maybe<&2, Nat>,
  +state: CypherQueryState,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryState>:
  match clause:
    case A.clause_match{optional, pattern, where_expr}:
      match state:
        case cypher_query_state{db, +rows}:
          E.eval_fold(
            List<&2, List<&2, R.CypherBinding>>,
            R.CypherEval<CypherQueryState>,
            match_rows_where_go(~hook, fuel, pattern, where_expr, rows, optional, False{}, db, params, Nil{}),
            error => R.eval_error{error},
            matched => R.eval_ok{cypher_query_state{db, matched}}
          )
    case A.clause_mandatory_match{pattern, where_expr}:
      match state:
        case cypher_query_state{db, +rows}:
          E.eval_fold(
            List<&2, List<&2, R.CypherBinding>>,
            R.CypherEval<CypherQueryState>,
            match_rows_where_go(~hook, fuel, pattern, where_expr, rows, False{}, True{}, db, params, Nil{}),
            error => R.eval_error{error},
            matched => R.eval_ok{cypher_query_state{db, matched}}
          )
    case A.clause_unwind{expression, variable}:
      match state:
        case cypher_query_state{db, +rows}:
          E.eval_fold(
            List<&2, List<&2, R.CypherBinding>>,
            R.CypherEval<CypherQueryState>,
            unwind_rows_go(fuel, expression, variable, rows, db, params, Nil{}, cap),
            error => R.eval_error{error},
            unwound => R.eval_ok{cypher_query_state{db, unwound}}
          )
    case A.clause_with{projection}:
      match state:
        case cypher_query_state{db, +rows}:
          E.eval_fold(
            PRJ.CypherProjectionResult,
            R.CypherEval<CypherQueryState>,
            PRJ.evaluate_projection(projection, rows, db, params, fuel),
            error => R.eval_error{error},
            result => R.eval_ok{
              cypher_query_state{db, R.runtime_list_map(
                PRJ.CypherProjectedRow,
                List<&2, R.CypherBinding>,
                projected_row_env,
                projection_result_rows(result)
              )}
            }
          )
    case A.clause_call{call}:
      match state:
        case cypher_query_state{db, +rows}:
          E.eval_fold(
            List<&2, List<&2, R.CypherBinding>>,
            R.CypherEval<CypherQueryState>,
            PR.eval_procedure_call(~PR.default_custom_run, call, rows, db, params, procedures, fuel),
            error => R.eval_error{error},
            called => R.eval_ok{cypher_query_state{db, called}}
          )

def query_state_to_update_state(state: CypherQueryState, next_id: U32) -> UE.CypherUpdateState:
  match state:
    case cypher_query_state{db, +rows}:
      UE.cypher_update_state{db, rows, next_id}

def update_state_to_query_state(state: UE.CypherUpdateState) -> CypherQueryState:
  match state:
    case UE.cypher_update_state{db, rows, _}:
      cypher_query_state{db, rows}

def update_state_next_id(state: UE.CypherUpdateState) -> U32:
  match state:
    case UE.cypher_update_state{_, _, next_id}:
      next_id

def eval_query_clauses_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> List<&2, T.CypherToken> -> List<&2, R.CypherBinding> -> R.CypherEval<A.CypherValue>,
  +fuel: Nat,
  clauses: List<&2, A.CypherQueryClause>,
  +state: CypherQueryState,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match clauses:
        case Nil{}:
          R.eval_ok{state}
        case A.clause_reading{reading} <> +rest:
          E.eval_fold(
            CypherQueryState,
            R.CypherEval<CypherQueryState>,
            eval_reading_clause(~hook, next_fuel, reading, unwind_cap(rest), state, params, procedures),
            error => R.eval_error{error},
            next_state => eval_query_clauses_go(~hook, next_fuel, rest, next_state, next_id, params, procedures)
          )
        case A.clause_updating{updating} <> rest:
          E.eval_fold(
            UE.CypherUpdateState,
            R.CypherEval<CypherQueryState>,
            UE.apply_updating_clauses(
              [updating],
              query_state_to_update_state(state, next_id),
              params,
              next_fuel
            ),
            error => R.eval_error{error},
            +update_state =>
              eval_query_clauses_go(~hook,
                next_fuel,
                rest,
                update_state_to_query_state(update_state),
                update_state_next_id(update_state),
                params,
                procedures
              )
          )

# --- EXISTS { subquery } ------------------------------------------------------
# The expression parser keeps the tokens between the braces; here they are
# parsed (a bare pattern with an optional WHERE reads as MATCH ...) and run
# with the outer row's bindings: true when some row comes out. A subquery
# may not update (InvalidClauseComposition).

def exists_tokens(+tokens: List<&2, T.CypherToken>) -> List<&2, T.CypherToken>:
  match tokens:
    case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, offset} <> _:
      T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", offset} <> tokens
    case _:
      tokens

def exists_clauses_update(clauses: List<&2, A.CypherQueryClause>) -> Bool:
  match clauses:
    case Nil{}:
      False{}
    case A.clause_updating{_} <> _:
      True{}
    case _ <> rest:
      exists_clauses_update(rest)

def exists_rows_value(state: CypherQueryState) -> A.CypherValue:
  match state:
    case cypher_query_state{_, rows}:
      match rows:
        case Nil{}:
          A.cypher_bool{False{}}
        case _ <> _:
          A.cypher_bool{True{}}

def run_exists.clauses(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> List<&2, T.CypherToken> -> List<&2, R.CypherBinding> -> R.CypherEval<A.CypherValue>,
  parsed: P.CypherParse<List<&2, A.CypherQueryClause>>,
  +fuel: Nat,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<A.CypherValue>:
  match parsed:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{+clauses, _}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        exists_clauses_update(clauses),
        R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidClauseComposition"}},
        E.eval_fold(
          CypherQueryState,
          R.CypherEval<A.CypherValue>,
          eval_query_clauses_go(~hook, fuel, clauses, cypher_query_state{db, [env]}, R.database_fresh_id(db), params, procedures),
          error => R.eval_error{error},
          state => R.eval_ok{exists_rows_value(state)}
        )
      )

# The runners: exists_hook_k runs a subquery whose own subqueries use
# exists_hook_(k-1), so EXISTS nests up to 4 deep (a template argument must be
# a closed name, so the depth is unrolled).
def exists_hook_0(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, tokens: List<&2, T.CypherToken>, env: List<&2, R.CypherBinding>) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_unsupported_pattern{}}

def exists_hook_1(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, tokens: List<&2, T.CypherToken>, env: List<&2, R.CypherBinding>) -> R.CypherEval<A.CypherValue>:
  run_exists.clauses(~exists_hook_0, QP.parse_query_clauses(P.cypher_parse_state{exists_tokens(tokens), 0, 0}), 1073741824n, db, env, params, PR.builtin_procedures())

def exists_hook_2(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, tokens: List<&2, T.CypherToken>, env: List<&2, R.CypherBinding>) -> R.CypherEval<A.CypherValue>:
  run_exists.clauses(~exists_hook_1, QP.parse_query_clauses(P.cypher_parse_state{exists_tokens(tokens), 0, 0}), 1073741824n, db, env, params, PR.builtin_procedures())

def exists_hook_3(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, tokens: List<&2, T.CypherToken>, env: List<&2, R.CypherBinding>) -> R.CypherEval<A.CypherValue>:
  run_exists.clauses(~exists_hook_2, QP.parse_query_clauses(P.cypher_parse_state{exists_tokens(tokens), 0, 0}), 1073741824n, db, env, params, PR.builtin_procedures())

def exists_hook_4(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, tokens: List<&2, T.CypherToken>, env: List<&2, R.CypherBinding>) -> R.CypherEval<A.CypherValue>:
  run_exists.clauses(~exists_hook_3, QP.parse_query_clauses(P.cypher_parse_state{exists_tokens(tokens), 0, 0}), 1073741824n, db, env, params, PR.builtin_procedures())

def eval_query_clauses(
  clauses: List<&2, A.CypherQueryClause>,
  state: CypherQueryState,
  next_id: U32,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, PR.CypherProcedure>,
  fuel: Nat
) -> R.CypherEval<CypherQueryState>:
  eval_query_clauses_go(~exists_hook_4, fuel, clauses, state, next_id, params, procedures)

def empty_query_result_from_state(state: CypherQueryState) -> R.CypherEval<CypherQueryResult>:
  match state:
    case cypher_query_state{db, +rows}:
      R.eval_ok{cypher_query_result{db, Nil{}, Nil{}}}

def node_scope_names(+pattern: A.CypherNodePattern) -> List<&2, String>:
  match pattern:
    case A.cypher_node_pattern{variable, _, _, _}:
      match variable:
        case None{}:
          Nil{}
        case Some{name}:
          [name]

def relationship_scope_names(+pattern: A.CypherRelationshipPattern) -> List<&2, String>:
  match pattern:
    case A.cypher_relationship_pattern{_, variable, _, _, _, _}:
      match variable:
        case None{}:
          Nil{}
        case Some{name}:
          [name]

def segment_scope_names(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, String>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{relationship, node} <> rest:
      List.append(&2, String, List.append(&2, String, relationship_scope_names(relationship), node_scope_names(node)), segment_scope_names(rest))

def chain_scope_names(+chain: A.CypherPatternChain) -> List<&2, String>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      List.append(&2, String, node_scope_names(start), segment_scope_names(segments))

def part_scope_names(parts: List<&2, A.CypherPatternPart>) -> List<&2, String>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      List.append(&2, String, chain_scope_names(chain), part_scope_names(rest))
    case A.pattern_part_named{variable, chain} <> rest:
      List.append(&2, String, variable <> chain_scope_names(chain), part_scope_names(rest))

def pattern_scope_names(+pattern: A.CypherPattern) -> List<&2, String>:
  match pattern:
    case A.cypher_pattern{parts}:
      part_scope_names(parts)

def yield_scope_names(items: List<&2, A.CypherYieldItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_yield_item{name, alias} <> rest:
      match alias:
        case None{}:
          name <> yield_scope_names(rest)
        case Some{yielded}:
          yielded <> yield_scope_names(rest)

def clause_scope_names(clause: A.CypherQueryClause) -> List<&2, String>:
  match clause:
    case A.clause_reading{reading}:
      match reading:
        case A.clause_match{_, pattern, _}:
          pattern_scope_names(pattern)
        case A.clause_mandatory_match{pattern, _}:
          pattern_scope_names(pattern)
        case A.clause_unwind{_, variable}:
          [variable]
        case A.clause_with{projection}:
          match projection:
            case A.cypher_projection{_, items, _, _, _, _}:
              PRJ.projection_columns(items)
        case A.clause_call{call}:
          match call:
            case A.cypher_procedure_call{_, _, _, yield_items, _}:
              yield_scope_names(yield_items)
    case A.clause_updating{updating}:
      match updating:
        case A.clause_create{pattern}:
          pattern_scope_names(pattern)
        case A.clause_merge{pattern, _}:
          pattern_scope_names(pattern)
        case _:
          Nil{}

def scope_add(+name: String, +names: List<&2, String>) -> List<&2, String>:
  Bool.pick(
    List<&2, String>,
    List.contains(~String, ~String.eq, names, name),
    names,
    List.append(&2, String, names, [name])
  )

def scope_add_all(+names: List<&2, String>, +into: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}:
      into
    case name <> rest:
      scope_add_all(rest, scope_add(name, into))

def clause_is_with(c: A.CypherQueryClause) -> Bool:
  match c:
    case A.clause_reading{A.clause_with{projection}}:
      True{}
    case _:
      False{}

def query_scope_go(
  +clauses: List<&2, A.CypherQueryClause>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match clauses:
    case Nil{}:
      acc
    case clause <> rest:
      Bool.pick(
        List<&2, String>,
        clause_is_with(clause),
        query_scope_go(rest, clause_scope_names(clause)),
        query_scope_go(rest, scope_add_all(clause_scope_names(clause), acc))
      )

def query_scope_names(clauses: List<&2, A.CypherQueryClause>) -> List<&2, String>:
  query_scope_go(clauses, Nil{})

def finish_query_projection(
  +fuel: Nat,
  projection: Maybe<&2, A.CypherProjection>,
  +state: CypherQueryState,
  +params: List<&2, R.CypherBinding>,
  +scope: List<&2, String>
) -> R.CypherEval<CypherQueryResult>:
  match projection:
    case Some{selected}:
      match state:
        case cypher_query_state{db, +rows}:
          E.eval_fold(
            PRJ.CypherProjectionResult,
            R.CypherEval<CypherQueryResult>,
            PRJ.evaluate_projection_with_scope(selected, rows, db, params, fuel, scope),
            error => R.eval_error{error},
            +result => R.eval_ok{cypher_query_result{db, projection_result_columns(result), projection_result_rows(result)}}
          )
    case None{}:
      empty_query_result_from_state(state)

def yield_columns(items: List<&2, A.CypherYieldItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_yield_item{name, None{}} <> rest:
      name <> yield_columns(rest)
    case A.cypher_yield_item{_, Some{alias}} <> rest:
      alias <> yield_columns(rest)

def columns_projection(columns: List<&2, String>) -> Maybe<&2, A.CypherProjection>:
  match columns:
    case Nil{}:
      None{}
    case _:
      Some{A.cypher_projection{
        False{},
        R.runtime_list_map(String, A.CypherReturnItem, name => A.cypher_return_item{A.expr_variable{name}, None{}, ""}, columns),
        None{},
        Nil{},
        None{},
        None{},
      }}

def call_columns(+yields: List<&2, A.CypherYieldItem>, +found: Maybe<&2, PR.CypherProcedure>) -> List<&2, String>:
  Bool.pick(
    List<&2, String>,
    PR.yields_all(yields),
    R.runtime_maybe_fold(PR.CypherProcedure, List<&2, String>, found, Nil{}, procedure => PR.procedure_columns(procedure)),
    yield_columns(yields)
  )

def call_projection(+call: A.CypherProcedureCall, +procedures: List<&2, PR.CypherProcedure>) -> Maybe<&2, A.CypherProjection>:
  match call:
    case A.cypher_procedure_call{_, _, _, yields, _}:
      columns_projection(call_columns(yields, PR.procedure_find(call, procedures)))

# A standalone CALL (the query's only clause, without RETURN) returns its
# yielded columns, or all the procedure's outputs.
def query_projection(
  +projection: Maybe<&2, A.CypherProjection>,
  +clauses: List<&2, A.CypherQueryClause>,
  +procedures: List<&2, PR.CypherProcedure>
) -> Maybe<&2, A.CypherProjection>:
  match projection:
    case Some{_}:
      projection
    case None{}:
      match clauses:
        case [A.clause_reading{A.clause_call{call}}]:
          call_projection(call, procedures)
        case _:
          None{}

def eval_single_query(
  +fuel: Nat,
  query: A.CypherQuery,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryResult>:
  match query:
    case A.query_single{+clauses, projection}:
      +initial : CypherQueryState = cypher_query_state{db, [Nil{}]}
      +fresh_id = R.database_fresh_id(db)
      E.eval_fold(
        CypherQueryState,
        R.CypherEval<CypherQueryResult>,
        eval_query_clauses_go(~exists_hook_4, fuel, clauses, initial, fresh_id, params, procedures),
        error => R.eval_error{error},
        final_state => finish_query_projection(
          fuel,
          query_projection(projection, clauses, procedures),
          final_state,
          params,
          query_scope_names(clauses)
        )
      )
    case A.query_union{_, _}:
      R.eval_error{R.runtime_unsupported_expression{}}

def values_equal_go(
  left: List<&2, A.CypherValue>,
  right: List<&2, A.CypherValue>
) -> Bool:
  match left right:
    case Nil{} Nil{}:
      True{}
    case Nil{} _:
      False{}
    case _ Nil{}:
      False{}
    case left_head <> left_rest right_head <> right_rest:
      Bool.and(
        R.value_eq(left_head, right_head),
        values_equal_go(left_rest, right_rest)
      )

def values_equal(
  left: List<&2, A.CypherValue>,
  right: List<&2, A.CypherValue>
) -> Bool:
  values_equal_go(left, right)

def projected_row_member(
  +row: PRJ.CypherProjectedRow,
  rows: List<&2, PRJ.CypherProjectedRow>
) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case existing <> rest:
      Bool.pick(
        Bool,
        values_equal(projected_row_values(row), projected_row_values(existing)),
        True{},
        projected_row_member(row, rest)
      )

def dedup_projected_rows_go(
  rows: List<&2, PRJ.CypherProjectedRow>,
  +acc: List<&2, PRJ.CypherProjectedRow>
) -> List<&2, PRJ.CypherProjectedRow>:
  match rows:
    case Nil{}:
      List.reverse(&2, PRJ.CypherProjectedRow, acc)
    case +row <> rest:
      +keep = Bool.not(projected_row_member(row, acc))
      dedup_projected_rows_go(rest, Bool.pick(List<&2, PRJ.CypherProjectedRow>, keep, row <> acc, acc))

# UNION matches columns by name: a later branch's rows are reordered to the
# first branch's columns (RETURN y, x UNION ... RETURN * lines up x with x)
def union_aligned_values(columns: List<&2, String>, +env: List<&2, R.CypherBinding>) -> List<&2, A.CypherValue>:
  match columns:
    case Nil{}:
      Nil{}
    case name <> rest:
      E.maybe_fold(A.CypherValue, A.CypherValue, R.env_get(name, env), A.cypher_null{}, value => value) <> union_aligned_values(rest, env)

def union_align_row(+columns: List<&2, String>, row: PRJ.CypherProjectedRow) -> PRJ.CypherProjectedRow:
  match row:
    case PRJ.cypher_projected_row{+env, source_rows, _}:
      PRJ.cypher_projected_row{env, source_rows, union_aligned_values(columns, env)}

def union_align_rows(+columns: List<&2, String>, rows: List<&2, PRJ.CypherProjectedRow>) -> List<&2, PRJ.CypherProjectedRow>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> rest:
      union_align_row(columns, row) <> union_align_rows(columns, rest)

def eval_union_branches_go(
  +fuel: Nat,
  branches: List<&2, A.CypherQuery>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>,
  +columns: List<&2, String>,
  +acc: List<&2, PRJ.CypherProjectedRow>,
  +first: Bool
) -> R.CypherEval<CypherQueryResult>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match branches:
        case Nil{}:
          R.eval_ok{cypher_query_result{db, columns, acc}}
        case branch <> rest:
          E.eval_fold(
            CypherQueryResult,
            R.CypherEval<CypherQueryResult>,
            eval_single_query(next_fuel, branch, db, params, procedures),
            error => R.eval_error{error},
            +result =>
              +next_columns = Bool.pick(List<&2, String>, first, query_result_columns(result), columns)
              eval_union_branches_go(
                next_fuel,
                rest,
                db,
                params,
                procedures,
                next_columns,
                List.append(&2, PRJ.CypherProjectedRow, acc, Bool.pick(List<&2, PRJ.CypherProjectedRow>, first, query_result_rows(result), union_align_rows(columns, query_result_rows(result)))),
                False{}
              )
          )

def eval_query(
  +fuel: Nat,
  query: A.CypherQuery,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryResult>:
  match query:
    case A.query_single{_, _}:
      eval_single_query(fuel, query, db, params, procedures)
    case A.query_union{branches, all}:
      E.eval_fold(
        CypherQueryResult,
        R.CypherEval<CypherQueryResult>,
        eval_union_branches_go(fuel, branches, db, params, procedures, Nil{}, Nil{}, True{}),
        error => R.eval_error{error},
        +result =>
          Bool.pick(
            R.CypherEval<CypherQueryResult>,
            all,
            R.eval_ok{result},
            R.eval_ok{
              cypher_query_result{
                query_result_db(result),
                query_result_columns(result),
                dedup_projected_rows_go(query_result_rows(result), Nil{})
              }
            }
          )
      )

def eval_query_default(
  query: A.CypherQuery,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryResult>:
  eval_query(default_query_fuel(), query, db, params, procedures)

# --- Laws --------------------------------------------------------------------

law empty_match_returns_no_rows:
  {eval_query_default(
    A.query_single{
      [
        A.clause_reading{
          A.clause_match{
            False{},
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{Some{"a"}, ["Missing"], None{}, None{}},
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
          [A.cypher_return_item{A.expr_variable{"a"}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    },
    R.empty_database(),
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    cypher_query_result{R.empty_database(), ["a"], Nil{}}
  } : R.CypherEval<CypherQueryResult>}

def empty_match_returns_no_rows():
  {==}

law unwind_and_return_preserves_values:
  {eval_query_default(
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{
              [A.expr_literal{A.cypher_integer{1}}, A.expr_literal{A.cypher_integer{2}}]
            },
            "x",
          }
        }
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"x"}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    },
    R.empty_database(),
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    cypher_query_result{
      R.empty_database(),
      ["x"],
      [
        PRJ.cypher_projected_row{
          [R.binding("x", A.cypher_integer{1})],
          [[R.binding("x", A.cypher_integer{1})]],
          [A.cypher_integer{1}],
        },
        PRJ.cypher_projected_row{
          [R.binding("x", A.cypher_integer{2})],
          [[R.binding("x", A.cypher_integer{2})]],
          [A.cypher_integer{2}],
        },
      ],
    }
  } : R.CypherEval<CypherQueryResult>}

def unwind_and_return_preserves_values():
  {==}

law update_then_with_sees_updated_binding:
  {eval_query_default(
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{[A.expr_literal{A.cypher_integer{1}}]},
            "x",
          }
        },
        A.clause_updating{
          A.clause_set{
            [
              A.set_variable{
                "y",
                A.expr_binary{
                  A.binary_add{},
                  A.expr_variable{"x"},
                  A.expr_literal{A.cypher_integer{1}},
                },
              }
            ]
          }
        },
        A.clause_reading{
          A.clause_with{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"y"}, None{}, ""}],
              None{},
              Nil{},
              None{},
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"y"}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    },
    R.empty_database(),
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    cypher_query_result{
      R.empty_database(),
      ["y"],
      [
        PRJ.cypher_projected_row{
          [R.binding("y", A.cypher_integer{2})],
          [[R.binding("y", A.cypher_integer{2})]],
          [A.cypher_integer{2}],
        },
      ],
    }
  } : R.CypherEval<CypherQueryResult>}

def update_then_with_sees_updated_binding():
  {==}

law create_ids_never_collide_with_database:
  {eval_query_default(
    A.query_single{
      [
        A.clause_updating{
          A.clause_create{
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{None{}, Nil{}, None{}, None{}},
                  Nil{},
                }
              }]
            }
          }
        }
      ],
      None{},
    },
    R.cypher_database{[A.cypher_node_value{"n0", ["Begin"], Nil{}}], Nil{}},
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    cypher_query_result{
      R.cypher_database{
        [A.cypher_node_value{"n0", ["Begin"], Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
        Nil{},
      },
      Nil{},
      Nil{},
    }
  } : R.CypherEval<CypherQueryResult>}

def create_ids_never_collide_with_database():
  {==}
