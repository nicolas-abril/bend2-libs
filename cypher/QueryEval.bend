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
import ./ExtendedParser.bend as XP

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
    case A.pattern_part_shortest{variable, _, chain}:
      List.append(&2, String, R.runtime_maybe_fold(String, List<&2, String>, variable, Nil{}, name => [name]), chain_names(chain))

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
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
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
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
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
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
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
                kept =>
                  +filtered = PE.keep_shortest(pattern, kept)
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
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expression: A.CypherExpr,
  cap: Maybe<&2, Nat>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match cap:
    case None{}:
      PX.eval_expression_with(~hook, expression, db, env, params, fuel)
    case Some{n}:
      unwind_value_capped(expression, n, db, env, params, fuel)

def unwind_rows_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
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
            unwind_value(~hook, expression, cap, db, env, params, next_fuel),
            error => R.eval_error{error},
            value =>
              E.eval_fold(
                List<&2, List<&2, R.CypherBinding>>,
                R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                unwind_value_rows(variable, value, env),
                error => R.eval_error{error},
                unwound => unwind_rows_go(~hook,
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
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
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
            unwind_rows_go(~hook, fuel, expression, variable, rows, db, params, Nil{}, cap),
            error => R.eval_error{error},
            unwound => R.eval_ok{cypher_query_state{db, unwound}}
          )
    case A.clause_with{projection}:
      match state:
        case cypher_query_state{db, +rows}:
          E.eval_fold(
            PRJ.CypherProjectionResult,
            R.CypherEval<CypherQueryState>,
            PRJ.evaluate_projection_hook(~hook, projection, rows, db, params, fuel),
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
    # run by eval_query_clauses_go
    case A.clause_subquery{_}:
      R.eval_error{R.runtime_unsupported_expression{}}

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

# --- Subqueries: CALL { }, EXISTS { }, COUNT { } ----------------------------------
# The parsers keep the tokens between the braces; here they are parsed into a
# query (EXISTS / COUNT: a bare pattern with an optional WHERE reads as MATCH
# ..., and the RETURN may be left out) and run by the hooks below.

def exists_tokens(+tokens: List<&2, T.CypherToken>) -> List<&2, T.CypherToken>:
  match tokens:
    case T.cypher_token{T.token_symbol{T.symbol_lparen{}}, _, offset} <> _:
      T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", offset} <> tokens
    case _:
      tokens

def subquery_parse_state(tokens: List<&2, T.CypherToken>) -> P.CypherParseState:
  P.cypher_parse_state{tokens, 0, 0}

def parse_subquery.end(token: T.CypherToken, +query: A.CypherQuery, +state: P.CypherParseState) -> R.CypherEval<A.CypherQuery>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      R.eval_ok{query}
    case _:
      R.eval_error{R.runtime_parse_error{"unexpected token in subquery", P.current_offset(state)}}

# without RETURN: the clauses alone
def parse_subquery.clauses(parsed: P.CypherParse<List<&2, A.CypherQueryClause>>) -> R.CypherEval<A.CypherQuery>:
  match parsed:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{clauses, +next_state}:
      parse_subquery.end(P.peek_token(next_state), A.query_single{clauses, None{}}, next_state)

def parse_subquery.full(parsed: P.CypherParse<A.CypherQuery>, +tokens: List<&2, T.CypherToken>) -> R.CypherEval<A.CypherQuery>:
  match parsed:
    case P.parse_ok{query, +next_state}:
      parse_subquery.end(P.peek_token(next_state), query, next_state)
    case P.parse_error{_, _}:
      parse_subquery.clauses(QP.parse_query_clauses(subquery_parse_state(tokens)))

def parse_subquery_tokens(+tokens: List<&2, T.CypherToken>) -> R.CypherEval<A.CypherQuery>:
  parse_subquery.full(QP.parse_query(subquery_parse_state(tokens)), tokens)

# The state after a clause sequence, with the next fresh entity id.
type CypherClausesOut is Data:
  clauses_out{state: CypherQueryState, next_id: U32}

def clauses_out_state(out: CypherClausesOut) -> CypherQueryState:
  match out:
    case clauses_out{state, _}:
      state

def clauses_out_next_id(out: CypherClausesOut) -> U32:
  match out:
    case clauses_out{_, next_id}:
      next_id

def subquery_result_db(result: PX.CypherSubqueryResult) -> R.CypherDatabase:
  match result:
    case PX.subquery_result{db, _, _}:
      db

def subquery_result_next_id(result: PX.CypherSubqueryResult) -> U32:
  match result:
    case PX.subquery_result{_, next_id, _}:
      next_id

def bind_all(bindings: List<&2, R.CypherBinding>, +env: List<&2, R.CypherBinding>) -> List<&2, R.CypherBinding>:
  match bindings:
    case Nil{}:
      env
    case R.cypher_binding{name, value} <> rest:
      bind_all(rest, R.env_set(name, value, env))

# each row a subquery yielded, joined to the input row (newest first onto acc)
def join_subquery_rows(
  rows: List<&2, List<&2, R.CypherBinding>>,
  +env: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      acc
    case row <> rest:
      join_subquery_rows(rest, env, bind_all(row, env) <> acc)

# After an updating subquery the rows' nodes and relationships are read again
# from the database (a value holds its entity's properties and labels).
def refresh_entity_value(+value: A.CypherValue, +db: R.CypherDatabase) -> A.CypherValue:
  match value:
    case A.cypher_node{A.cypher_node_value{id, _, _}}:
      R.runtime_maybe_fold(A.CypherNodeValue, A.CypherValue, R.node_get_by_id(id, db), value, node => A.cypher_node{node})
    case A.cypher_relationship{A.cypher_relationship_value{id, _, _, _, _}}:
      R.runtime_maybe_fold(A.CypherRelationshipValue, A.CypherValue, R.relationship_get_by_id(id, db), value, rel => A.cypher_relationship{rel})
    case _:
      value

def refresh_env(env: List<&2, R.CypherBinding>, +db: R.CypherDatabase) -> List<&2, R.CypherBinding>:
  match env:
    case Nil{}:
      Nil{}
    case R.cypher_binding{name, value} <> rest:
      R.cypher_binding{name, refresh_entity_value(value, db)} <> refresh_env(rest, db)

def refresh_rows(rows: List<&2, List<&2, R.CypherBinding>>, +db: R.CypherDatabase) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> rest:
      refresh_env(row, db) <> refresh_rows(rest, db)

def refresh_rows_if(updates: Bool, +rows: List<&2, List<&2, R.CypherBinding>>, +db: R.CypherDatabase) -> List<&2, List<&2, R.CypherBinding>>:
  match updates:
    case True{}:
      refresh_rows(rows, db)
    case False{}:
      rows

def refresh_env_if(updates: Bool, +env: List<&2, R.CypherBinding>, +db: R.CypherDatabase) -> List<&2, R.CypherBinding>:
  match updates:
    case True{}:
      refresh_env(env, db)
    case False{}:
      env

# CALL { ... } row by row: each input row runs the subquery (seeing the updates
# of the rows before it) and is joined to the rows it yields
def call_subquery_rows(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  +query: A.CypherQuery,
  +updates: Bool,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherClausesOut>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{clauses_out{cypher_query_state{db, refresh_rows_if(updates, List.reverse(&2, List<&2, R.CypherBinding>, acc), db)}, next_id}}
        case row <> rest:
          +env = refresh_env_if(updates, row, db)
          E.eval_fold(
            PX.CypherSubqueryResult,
            R.CypherEval<CypherClausesOut>,
            hook(db, params, PX.subquery_call{query, next_id}, env),
            error => R.eval_error{error},
            +result => call_subquery_rows(~hook, next_fuel, query, updates, rest, subquery_result_db(result), subquery_result_next_id(result), params, join_subquery_rows(PX.subquery_result_rows(result), env, acc))
          )

# --- Updates whose expressions hold patterns or subqueries ---------------------------
# UpdateEval evaluates with ExprEval, which cannot match patterns or run
# subqueries. A SET whose values (or a FOREACH whose list) hold them runs row by row: in each row (read
# again from the database the rows before it changed) those values are first
# rewritten into the literals they evaluate to, then the SET applies to that row.

def set_items_values(items: List<&2, A.CypherSetItem>) -> List<&2, A.CypherExpr>:
  match items:
    case Nil{}:
      Nil{}
    case A.set_property{_, value} <> rest:
      value <> set_items_values(rest)
    case A.set_variable{_, value} <> rest:
      value <> set_items_values(rest)
    case A.set_label_update{_, _, value} <> rest:
      value <> set_items_values(rest)
    case A.set_map_append{_, value} <> rest:
      value <> set_items_values(rest)
    case _ <> rest:
      set_items_values(rest)

def set_items_with(items: List<&2, A.CypherSetItem>, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherSetItem>:
  match items:
    case Nil{}:
      Nil{}
    case A.set_property{target, _} <> rest:
      A.set_property{target, PX.first_expr(values)} <> set_items_with(rest, List.drop(&2, A.CypherExpr, values, 1n))
    case A.set_variable{variable, _} <> rest:
      A.set_variable{variable, PX.first_expr(values)} <> set_items_with(rest, List.drop(&2, A.CypherExpr, values, 1n))
    case A.set_label_update{variable, operation, _} <> rest:
      A.set_label_update{variable, operation, PX.first_expr(values)} <> set_items_with(rest, List.drop(&2, A.CypherExpr, values, 1n))
    case A.set_map_append{variable, _} <> rest:
      A.set_map_append{variable, PX.first_expr(values)} <> set_items_with(rest, List.drop(&2, A.CypherExpr, values, 1n))
    case item <> rest:
      item <> set_items_with(rest, values)

def update_exprs(updating: A.CypherUpdatingClause) -> List<&2, A.CypherExpr>:
  match updating:
    case A.clause_set{items}:
      set_items_values(items)
    case A.clause_foreach{_, list, _}:
      [list]
    case _:
      Nil{}

def update_with_exprs(updating: A.CypherUpdatingClause, +values: List<&2, A.CypherExpr>) -> A.CypherUpdatingClause:
  match updating:
    case A.clause_set{items}:
      A.clause_set{set_items_with(items, values)}
    case A.clause_foreach{variable, _, updates}:
      A.clause_foreach{variable, PX.first_expr(values), updates}
    case _:
      updating

def update_has_pattern(updating: A.CypherUpdatingClause) -> Bool:
  PX.has_pattern(A.expr_list{update_exprs(updating)})

def update_state_db(state: UE.CypherUpdateState) -> R.CypherDatabase:
  match state:
    case UE.cypher_update_state{db, _, _}:
      db

def update_state_rows(state: UE.CypherUpdateState) -> List<&2, List<&2, R.CypherBinding>>:
  match state:
    case UE.cypher_update_state{_, rows, _}:
      rows

def update_rows_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  +updating: A.CypherUpdatingClause,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherClausesOut>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{clauses_out{cypher_query_state{db, refresh_rows(List.reverse(&2, List<&2, R.CypherBinding>, acc), db)}, next_id}}
        case row <> rest:
          +env = refresh_env(row, db)
          E.eval_fold(
            List<&2, A.CypherExpr>,
            R.CypherEval<CypherClausesOut>,
            PX.subst_go(~hook, next_fuel, db, params, PX.subst_args{update_exprs(updating), env, Nil{}}),
            error => R.eval_error{error},
            values => E.eval_fold(
              UE.CypherUpdateState,
              R.CypherEval<CypherClausesOut>,
              UE.apply_updating_clauses([update_with_exprs(updating, values)], UE.cypher_update_state{db, [env], next_id}, params, next_fuel),
              error => R.eval_error{error},
              +state => update_rows_go(~hook, next_fuel, updating, rest, update_state_db(state), update_state_next_id(state), params, List.reverse.go(&2, List<&2, R.CypherBinding>, update_state_rows(state), acc))
            )
          )

def apply_update(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  +updating: A.CypherUpdatingClause,
  +state: CypherQueryState,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherClausesOut>:
  match state:
    case cypher_query_state{+db, +rows}:
      Bool.pick(
        R.CypherEval<CypherClausesOut>,
        update_has_pattern(updating),
        update_rows_go(~hook, fuel, updating, rows, db, next_id, params, Nil{}),
        E.eval_fold(
          UE.CypherUpdateState,
          R.CypherEval<CypherClausesOut>,
          UE.apply_updating_clauses([updating], UE.cypher_update_state{db, rows, next_id}, params, fuel),
          error => R.eval_error{error},
          +update_state => R.eval_ok{clauses_out{update_state_to_query_state(update_state), update_state_next_id(update_state)}}
        )
      )

def eval_query_clauses_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  clauses: List<&2, A.CypherQueryClause>,
  +state: CypherQueryState,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherClausesOut>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match clauses:
        case Nil{}:
          R.eval_ok{clauses_out{state, next_id}}
        case A.clause_reading{A.clause_subquery{+tokens}} <> rest:
          match state:
            case cypher_query_state{db, rows}:
              E.eval_fold(
                A.CypherQuery,
                R.CypherEval<CypherClausesOut>,
                parse_subquery_tokens(tokens),
                error => R.eval_error{error},
                query => E.eval_fold(
                  CypherClausesOut,
                  R.CypherEval<CypherClausesOut>,
                  call_subquery_rows(~hook, next_fuel, query, XP.tokens_have_update(tokens), rows, db, next_id, params, Nil{}),
                  error => R.eval_error{error},
                  +out => eval_query_clauses_go(~hook, next_fuel, rest, clauses_out_state(out), clauses_out_next_id(out), params, procedures)
                )
              )
        case A.clause_reading{reading} <> +rest:
          E.eval_fold(
            CypherQueryState,
            R.CypherEval<CypherClausesOut>,
            eval_reading_clause(~hook, next_fuel, reading, unwind_cap(rest), state, params, procedures),
            error => R.eval_error{error},
            next_state => eval_query_clauses_go(~hook, next_fuel, rest, next_state, next_id, params, procedures)
          )
        case A.clause_updating{updating} <> rest:
          E.eval_fold(
            CypherClausesOut,
            R.CypherEval<CypherClausesOut>,
            apply_update(~hook, next_fuel, updating, state, next_id, params),
            error => R.eval_error{error},
            +out => eval_query_clauses_go(~hook, next_fuel, rest, clauses_out_state(out), clauses_out_next_id(out), params, procedures)
          )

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
    case A.pattern_part_shortest{variable, _, chain} <> rest:
      List.append(&2, String, List.append(&2, String, R.runtime_maybe_fold(String, List<&2, String>, variable, Nil{}, name => [name]), chain_scope_names(chain)), part_scope_names(rest))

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

# the columns a CALL subquery returns (its first branch's)
def subquery_scope_names(parsed: R.CypherEval<A.CypherQuery>) -> List<&2, String>:
  match parsed:
    case R.eval_ok{A.query_single{_, Some{A.cypher_projection{_, items, _, _, _, _}}}}:
      PRJ.projection_columns(items)
    case R.eval_ok{A.query_union{A.query_single{_, Some{A.cypher_projection{_, items, _, _, _, _}}} <> _, _}}:
      PRJ.projection_columns(items)
    case _:
      Nil{}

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
        case A.clause_subquery{tokens}:
          subquery_scope_names(parse_subquery_tokens(tokens))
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
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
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
            PRJ.evaluate_projection_with_scope_hook(~hook, selected, rows, db, params, fuel, scope),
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

# --- Running a subquery -----------------------------------------------------------
# A branch starts from the outer row when it is correlated (EXISTS / COUNT see
# the outer variables; a CALL subquery imports them with a leading WITH), else
# from one empty row. A CALL subquery without RETURN (a unit subquery) yields
# one empty row, so each input row passes through once; EXISTS / COUNT without
# RETURN count the rows of their clauses. UNION branches run in sequence (each
# sees the updates of the ones before) and UNION removes duplicate rows.

def clauses_start_with_with(clauses: List<&2, A.CypherQueryClause>) -> Bool:
  match clauses:
    case A.clause_reading{A.clause_with{_}} <> _:
      True{}
    case _:
      False{}

def projected_rows_envs(rows: List<&2, PRJ.CypherProjectedRow>) -> List<&2, List<&2, R.CypherBinding>>:
  R.runtime_list_map(PRJ.CypherProjectedRow, List<&2, R.CypherBinding>, projected_row_env, rows)

def binding_value_eq(+value: A.CypherValue, found: Maybe<&2, A.CypherValue>) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{other}:
      R.value_eq(value, other)

def binding_in(binding: R.CypherBinding, row: List<&2, R.CypherBinding>) -> Bool:
  match binding:
    case R.cypher_binding{name, value}:
      binding_value_eq(value, R.env_get(name, row))

def bindings_in(bindings: List<&2, R.CypherBinding>, +row: List<&2, R.CypherBinding>) -> Bool:
  match bindings:
    case Nil{}:
      True{}
    case binding <> rest:
      Bool.and(binding_in(binding, row), bindings_in(rest, row))

def row_member(+row: List<&2, R.CypherBinding>, rows: List<&2, List<&2, R.CypherBinding>>) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case existing <> rest:
      Bool.or(bindings_in(row, existing), row_member(row, rest))

def dedup_rows_go(rows: List<&2, List<&2, R.CypherBinding>>, +acc: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      List.reverse(&2, List<&2, R.CypherBinding>, acc)
    case +row <> rest:
      dedup_rows_go(rest, Bool.pick(List<&2, List<&2, R.CypherBinding>>, row_member(row, acc), acc, row <> acc))

def subquery_finish(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  out: CypherClausesOut,
  projection: Maybe<&2, A.CypherProjection>,
  +unit_row: Bool,
  +scope: List<&2, String>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<PX.CypherSubqueryResult>:
  match out:
    case clauses_out{cypher_query_state{+db, rows}, next_id}:
      match projection:
        case None{}:
          R.eval_ok{PX.subquery_result{db, next_id, Bool.pick(List<&2, List<&2, R.CypherBinding>>, unit_row, [Nil{}], rows)}}
        case Some{selected}:
          E.eval_fold(
            PRJ.CypherProjectionResult,
            R.CypherEval<PX.CypherSubqueryResult>,
            PRJ.evaluate_projection_with_scope_hook(~hook, selected, rows, db, params, fuel, scope),
            error => R.eval_error{error},
            result => R.eval_ok{PX.subquery_result{db, next_id, projected_rows_envs(projection_result_rows(result))}}
          )

def subquery_branch(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  branch: A.CypherQuery,
  +correlated: Bool,
  +unit_row: Bool,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<PX.CypherSubqueryResult>:
  match branch:
    case A.query_single{+clauses, projection}:
      +initial = Bool.pick(List<&2, List<&2, R.CypherBinding>>, Bool.or(correlated, clauses_start_with_with(clauses)), [env], [Nil{}])
      E.eval_fold(
        CypherClausesOut,
        R.CypherEval<PX.CypherSubqueryResult>,
        eval_query_clauses_go(~hook, fuel, clauses, cypher_query_state{db, initial}, next_id, params, PR.builtin_procedures()),
        error => R.eval_error{error},
        out => subquery_finish(~hook, fuel, out, projection, unit_row, query_scope_names(clauses), params)
      )
    case A.query_union{_, _}:
      R.eval_error{R.runtime_unsupported_expression{}}

def subquery_branches(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  branches: List<&2, A.CypherQuery>,
  +correlated: Bool,
  +unit_row: Bool,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +env: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<PX.CypherSubqueryResult>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match branches:
        case Nil{}:
          R.eval_ok{PX.subquery_result{db, next_id, List.reverse(&2, List<&2, R.CypherBinding>, acc)}}
        case branch <> rest:
          E.eval_fold(
            PX.CypherSubqueryResult,
            R.CypherEval<PX.CypherSubqueryResult>,
            subquery_branch(~hook, next_fuel, branch, correlated, unit_row, db, next_id, params, env),
            error => R.eval_error{error},
            +result => subquery_branches(~hook, next_fuel, rest, correlated, unit_row, subquery_result_db(result), subquery_result_next_id(result), params, env, List.reverse.go(&2, List<&2, R.CypherBinding>, PX.subquery_result_rows(result), acc))
          )

def subquery_dedup(+all: Bool, +result: PX.CypherSubqueryResult) -> PX.CypherSubqueryResult:
  match result:
    case PX.subquery_result{db, next_id, rows}:
      PX.subquery_result{db, next_id, Bool.pick(List<&2, List<&2, R.CypherBinding>>, all, rows, dedup_rows_go(rows, Nil{}))}

def run_subquery_query(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  query: A.CypherQuery,
  +correlated: Bool,
  +unit_row: Bool,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<PX.CypherSubqueryResult>:
  match query:
    case A.query_single{_, _}:
      subquery_branch(~hook, default_query_fuel(), query, correlated, unit_row, db, next_id, params, env)
    case A.query_union{branches, +all}:
      E.eval_fold(
        PX.CypherSubqueryResult,
        R.CypherEval<PX.CypherSubqueryResult>,
        subquery_branches(~hook, default_query_fuel(), branches, correlated, unit_row, db, next_id, params, env, Nil{}),
        error => R.eval_error{error},
        result => R.eval_ok{subquery_dedup(all, result)}
      )

def run_subquery_parsed(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  parsed: R.CypherEval<A.CypherQuery>,
  +correlated: Bool,
  +unit_row: Bool,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<PX.CypherSubqueryResult>:
  match parsed:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{query}:
      run_subquery_query(~hook, query, correlated, unit_row, db, next_id, params, env)

def run_subquery(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  request: PX.CypherSubquery,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<PX.CypherSubqueryResult>:
  match request:
    case PX.subquery_exists{tokens}:
      run_subquery_parsed(~hook, parse_subquery_tokens(exists_tokens(tokens)), True{}, False{}, db, R.database_fresh_id(db), params, env)
    case PX.subquery_count{tokens}:
      run_subquery_parsed(~hook, parse_subquery_tokens(exists_tokens(tokens)), True{}, False{}, db, R.database_fresh_id(db), params, env)
    case PX.subquery_call{query, next_id}:
      run_subquery_query(~hook, query, False{}, True{}, db, next_id, params, env)

# The runners: subquery_hook_k runs a subquery whose own subqueries use
# subquery_hook_(k-1), so subqueries nest up to 5 deep (a template argument must
# be a closed name, so the depth is unrolled).
def subquery_hook_0(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: PX.CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<PX.CypherSubqueryResult>:
  R.eval_error{R.runtime_unsupported_pattern{}}

def subquery_hook_1(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: PX.CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<PX.CypherSubqueryResult>:
  run_subquery(~subquery_hook_0, request, db, params, env)

def subquery_hook_2(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: PX.CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<PX.CypherSubqueryResult>:
  run_subquery(~subquery_hook_1, request, db, params, env)

def subquery_hook_3(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: PX.CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<PX.CypherSubqueryResult>:
  run_subquery(~subquery_hook_2, request, db, params, env)

def subquery_hook_4(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: PX.CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<PX.CypherSubqueryResult>:
  run_subquery(~subquery_hook_3, request, db, params, env)

def subquery_hook_5(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: PX.CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<PX.CypherSubqueryResult>:
  run_subquery(~subquery_hook_4, request, db, params, env)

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
        CypherClausesOut,
        R.CypherEval<CypherQueryResult>,
        eval_query_clauses_go(~subquery_hook_5, fuel, clauses, initial, fresh_id, params, procedures),
        error => R.eval_error{error},
        out => finish_query_projection(
          ~subquery_hook_5,
          fuel,
          query_projection(projection, clauses, procedures),
          clauses_out_state(out),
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

# --- Subquery and shortestPath laws (queries as text) ------------------------------

def law_rows(result: CypherQueryResult) -> List<&2, List<&2, A.CypherValue>>:
  R.runtime_list_map(PRJ.CypherProjectedRow, List<&2, A.CypherValue>, projected_row_values, query_result_rows(result))

def law_run_parsed(parsed: P.CypherParse<A.CypherQuery>) -> R.CypherEval<List<&2, List<&2, A.CypherValue>>>:
  match parsed:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{query, _}:
      E.eval_fold(
        CypherQueryResult,
        R.CypherEval<List<&2, List<&2, A.CypherValue>>>,
        eval_query_default(query, R.empty_database(), Nil{}, PR.builtin_procedures()),
        error => R.eval_error{error},
        result => R.eval_ok{law_rows(result)}
      )

# the rows of a query run on the empty graph
def law_run(text: String) -> R.CypherEval<List<&2, List<&2, A.CypherValue>>>:
  law_run_parsed(QP.parse_query_text(text))

def law_int(n: U32) -> A.CypherValue:
  A.cypher_integer{n}

law call_subquery_joins_rows:
  {[
    law_run("CALL { UNWIND [1, 2] AS x RETURN x } RETURN x"),
    law_run("UNWIND [1, 2] AS i CALL { WITH i RETURN i * 10 AS j } RETURN i, j"),
    law_run("UNWIND [1, 2] AS i CALL { UNWIND [7, 8] AS j RETURN j } RETURN i, j"),
    law_run("CALL { RETURN 1 AS x UNION RETURN 1 AS x } RETURN x"),
    law_run("CALL { RETURN 1 AS x, 2 AS y UNION ALL RETURN 3 AS y, 4 AS x } RETURN x, y")
  ] == [
    R.eval_ok{[[law_int(1)], [law_int(2)]]},
    R.eval_ok{[[law_int(1), law_int(10)], [law_int(2), law_int(20)]]},
    R.eval_ok{[[law_int(1), law_int(7)], [law_int(1), law_int(8)], [law_int(2), law_int(7)], [law_int(2), law_int(8)]]},
    R.eval_ok{[[law_int(1)]]},
    R.eval_ok{[[law_int(1), law_int(2)], [law_int(4), law_int(3)]]}
  ] : List<&2, R.CypherEval<List<&2, List<&2, A.CypherValue>>>>}

def call_subquery_joins_rows():
  {==}

# a unit subquery (no RETURN) runs once per row for its updates; the rows pass through
law unit_subquery_runs_per_row:
  {law_run("UNWIND [1, 2, 3] AS i CALL { CREATE (:N) } WITH count(*) AS rows MATCH (n:N) RETURN rows, count(n) AS nodes")
    == R.eval_ok{[[law_int(3), law_int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def unit_subquery_runs_per_row():
  {==}

# EXISTS { } and COUNT { } in projections and in SET
law subqueries_in_expressions:
  {[
    law_run("RETURN COUNT { UNWIND [1, 2, 3] AS x RETURN x } AS c, EXISTS { UNWIND [] AS x RETURN x } AS e"),
    law_run("UNWIND [1, 2] AS i RETURN i ORDER BY COUNT { UNWIND range(1, i) AS x RETURN x } DESC"),
    law_run("CREATE (n:N) SET n.c = COUNT { MATCH (m:N) RETURN m } RETURN n.c AS c"),
    law_run("CREATE (n:N)-[:R]->(:M) FOREACH (m IN [(n)-->(x) | x] | SET m.seen = true) WITH 1 AS one MATCH (m:M) RETURN m.seen AS s")
  ] == [
    R.eval_ok{[[law_int(3), A.cypher_bool{False{}}]]},
    R.eval_ok{[[law_int(2)], [law_int(1)]]},
    R.eval_ok{[[law_int(1)]]},
    R.eval_ok{[[A.cypher_bool{True{}}]]}
  ] : List<&2, R.CypherEval<List<&2, List<&2, A.CypherValue>>>>}

def subqueries_in_expressions():
  {==}

# shortestPath keeps, per pair of ends, the least path among those passing the WHERE
law shortest_path_after_where:
  {[
    law_run("CREATE (a:A)-[:R]->(:B)-[:R]->(c:C), (a)-[:R]->(c) WITH a MATCH p = shortestPath((a)-[*]->(:C)) RETURN length(p) AS l"),
    law_run("CREATE (a:A)-[:R]->(:B)-[:R]->(c:C), (a)-[:R]->(c) WITH a MATCH p = shortestPath((a)-[*]->(:C)) WHERE length(p) > 1 RETURN length(p) AS l"),
    law_run("CREATE (a:A)-[:R]->(:B)-[:R]->(c:C), (a)-[:R]->(:D)-[:R]->(c) WITH a MATCH p = allShortestPaths((a)-[*]->(:C)) RETURN length(p) AS l")
  ] == [
    R.eval_ok{[[law_int(1)]]},
    R.eval_ok{[[law_int(2)]]},
    R.eval_ok{[[law_int(2)], [law_int(2)]]}
  ] : List<&2, R.CypherEval<List<&2, List<&2, A.CypherValue>>>>}

def shortest_path_after_where():
  {==}
