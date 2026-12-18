import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Integer.bend as I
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

def part_names(part: A.CypherPatternPart) -> List<&2, String>:
  match part:
    case A.pattern_part_anonymous{chain}:
      PX.chain_names(chain)
    case A.pattern_part_named{variable, chain}:
      variable <> PX.chain_names(chain)
    case A.pattern_part_shortest{variable, _, chain}:
      List.append(&2, String, R.runtime_maybe_fold(String, List<&2, String>, variable, Nil{}, name => [name]), PX.chain_names(chain))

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

# the rows whose WHERE is true (acc: the kept ones, newest first); false and
# null drop a row, any other value is a TypeError (a WHERE is a predicate)
def filter_where_rows_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match where_expr rows:
    case None{} _:
      R.eval_ok{List.reverse.go(&2, List<&2, R.CypherBinding>, acc, rows)}
    case Some{_} Nil{}:
      R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
    case Some{+expr} +env <> rest:
      R.eval_bind(
        Bool,
        List<&2, List<&2, R.CypherBinding>>,
        PRJ.projection_where_check_result(PX.eval_expression_with(~hook, expr, db, env, params)),
        passed => filter_where_rows_go(~hook, Some{expr}, rest, db, params, Bool.pick(List<&2, List<&2, R.CypherBinding>>, passed, env <> acc, acc))
      )

# MATCH with its WHERE, row by row: an OPTIONAL MATCH whose matches the WHERE
# removes still yields its row, with the pattern's new variables null.
def rows_is_empty_q(rows: List<&2, List<&2, R.CypherBinding>>) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case _:
      False{}

# MANDATORY MATCH: a row without a match fails the query
def mandatory_rows(
  failed: Bool,
  rows: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match failed:
    case True{}:
      R.eval_error{R.runtime_semantic_error{"EntityNotFound", "MandatoryMatchFailed"}}
    case False{}:
      R.eval_ok{rows}

def match_rows_where_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +pattern: A.CypherPattern,
  +where_expr: Maybe<&2, A.CypherExpr>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +optional: Bool,
  +mandatory: Bool,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
    case +env <> +rest:
      +lifted = PE.lift_conditions(PE.with_hidden_names(pattern))
      +named = PE.lifted_pattern(lifted)
      R.eval_bind(
        List<&2, List<&2, R.CypherBinding>>,
        List<&2, List<&2, R.CypherBinding>>,
        PE.match_pattern(named, db, env, params),
        outputs =>
          R.eval_bind(
            List<&2, List<&2, R.CypherBinding>>,
            List<&2, List<&2, R.CypherBinding>>,
            filter_where_rows_go(~hook, PE.and_maybe(PE.lifted_condition(lifted), where_expr), outputs, db, params, Nil{}),
            kept =>
              +filtered = PE.drop_hidden_names(named, PE.keep_shortest(named, kept))
              +selected = Bool.pick(
                List<&2, List<&2, R.CypherBinding>>,
                optional,
                optional_outputs(filtered, [null_pattern_bindings(pattern, env)]),
                filtered
              )
              R.eval_bind(
                List<&2, List<&2, R.CypherBinding>>,
                List<&2, List<&2, R.CypherBinding>>,
                mandatory_rows(Bool.and(mandatory, rows_is_empty_q(filtered)), selected),
                found => match_rows_where_go(
                  ~hook,
                  pattern,
                  where_expr,
                  rest,
                  optional,
                  mandatory,
                  db,
                  params,
                  List.reverse.go(&2, List<&2, R.CypherBinding>, found, acc)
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
# Such a WITH (no DISTINCT, ORDER BY or aggregation: every item a variable,
# SKIP and LIMIT integer literals) reads only the first SKIP + LIMIT rows, so the
# UNWIND makes only those (a range(...) is generated only that far). A WHERE
# filters the rows LIMIT leaves, so it reads no others.

def u32_count(n: Maybe<&2, U32>) -> Maybe<&2, Nat>:
  match n:
    case None{}:
      None{}
    case Some{value}:
      Some{U32.to_nat(value)}

def literal_count(e: Maybe<&2, A.CypherExpr>) -> Maybe<&2, Nat>:
  match e:
    case None{}:
      Some{0n}
    case Some{A.expr_literal{value}}:
      u32_count(I.to_u32(value))
    case _:
      None{}

def limit_count(e: Maybe<&2, A.CypherExpr>) -> Maybe<&2, Nat>:
  match e:
    case Some{A.expr_literal{value}}:
      u32_count(I.to_u32(value))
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
    case A.cypher_projection{False{}, items, _, Nil{}, skip, limit}:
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

# a match, not Bool.pick: only the chosen branch is evaluated (an uncapped range never is).
# Expressions are evaluated as without a cap (patterns and subqueries too)
def unwind_value_capped.go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  is_range: Bool,
  +expression: A.CypherExpr,
  cap: Nat,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match is_range:
    case True{}:
      match expression:
        case A.expr_function{_, args, _}:
          R.eval_bind(
            A.CypherValue,
            A.CypherValue,
            PX.eval_expression_with(~hook, A.expr_list{args}, db, env, params),
            values => range_capped_list(values, cap)
          )
        case _:
          PX.eval_expression_with(~hook, expression, db, env, params)
    case False{}:
      PX.eval_expression_with(~hook, expression, db, env, params)

def unwind_is_range(expression: A.CypherExpr) -> Bool:
  match expression:
    case A.expr_function{name, _, distinct}:
      Bool.and(E.is_range_name(name), Bool.not(distinct))
    case _:
      False{}

def unwind_value_capped(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expression: A.CypherExpr,
  cap: Nat,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  unwind_value_capped.go(~hook, unwind_is_range(expression), expression, cap, db, env, params)

def unwind_value(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expression: A.CypherExpr,
  cap: Maybe<&2, Nat>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match cap:
    case None{}:
      PX.eval_expression_with(~hook, expression, db, env, params)
    case Some{n}:
      unwind_value_capped(~hook, expression, n, db, env, params)

def unwind_rows_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expression: A.CypherExpr,
  +variable: String,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>,
  +cap: Maybe<&2, Nat>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match rows:
    case Nil{}:
      R.eval_ok{take_cap(cap, List.reverse(&2, List<&2, R.CypherBinding>, acc))}
    case +env <> +rest:
      R.eval_bind(
        A.CypherValue,
        List<&2, List<&2, R.CypherBinding>>,
        unwind_value(~hook, expression, cap, db, env, params),
        value =>
          R.eval_bind(
            List<&2, List<&2, R.CypherBinding>>,
            List<&2, List<&2, R.CypherBinding>>,
            unwind_value_rows(variable, value, env),
            unwound => unwind_rows_go(~hook,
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
          R.eval_bind(
            List<&2, List<&2, R.CypherBinding>>,
            CypherQueryState,
            match_rows_where_go(~hook, pattern, where_expr, rows, optional, False{}, db, params, Nil{}),
            matched => R.eval_ok{cypher_query_state{db, matched}}
          )
    case A.clause_mandatory_match{pattern, where_expr}:
      match state:
        case cypher_query_state{db, +rows}:
          R.eval_bind(
            List<&2, List<&2, R.CypherBinding>>,
            CypherQueryState,
            match_rows_where_go(~hook, pattern, where_expr, rows, False{}, True{}, db, params, Nil{}),
            matched => R.eval_ok{cypher_query_state{db, matched}}
          )
    case A.clause_unwind{expression, variable}:
      match state:
        case cypher_query_state{db, +rows}:
          R.eval_bind(
            List<&2, List<&2, R.CypherBinding>>,
            CypherQueryState,
            unwind_rows_go(~hook, expression, variable, rows, db, params, Nil{}, cap),
            unwound => R.eval_ok{cypher_query_state{db, unwound}}
          )
    case A.clause_with{projection}:
      match state:
        case cypher_query_state{db, +rows}:
          R.eval_bind(
            PRJ.CypherProjectionResult,
            CypherQueryState,
            PRJ.evaluate_projection_hook(~hook, projection, rows, db, params),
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
          R.eval_bind(
            List<&2, List<&2, R.CypherBinding>>,
            CypherQueryState,
            PR.eval_procedure_call(~PR.default_custom_run, call, rows, db, params, procedures),
            called => R.eval_ok{cypher_query_state{db, called}}
          )
    # run by eval_query_clauses_go
    case A.clause_subquery{_}:
      R.eval_error{R.runtime_unsupported_expression{}}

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
  +query: A.CypherQuery,
  +updates: Bool,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherClausesOut>:
  match rows:
    case Nil{}:
      R.eval_ok{clauses_out{cypher_query_state{db, refresh_rows_if(updates, List.reverse(&2, List<&2, R.CypherBinding>, acc), db)}, next_id}}
    case row <> rest:
      +env = refresh_env_if(updates, row, db)
      R.eval_bind(
        PX.CypherSubqueryResult,
        CypherClausesOut,
        hook(db, params, PX.subquery_call{query, next_id}, env),
        +result => call_subquery_rows(~hook, query, updates, rest, subquery_result_db(result), subquery_result_next_id(result), params, join_subquery_rows(PX.subquery_result_rows(result), env, acc))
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

# A pattern's expressions (each node's and relationship's properties and
# inline WHERE, in order) and the pattern with them replaced, so that CREATE
# and MERGE patterns go through the same row-by-row evaluation as SET.
def maybe_exprs(m: Maybe<&2, A.CypherExpr>, +rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case None{}:
      rest
    case Some{e}:
      e <> rest

def maybe_with(m: Maybe<&2, A.CypherExpr>, values: List<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match m:
    case None{}:
      None{}
    case Some{_}:
      Some{PX.first_expr(values)}

# a property map whose value was computed is written out again, entry by
# entry, as the matcher takes only maps written out (PatternEval.properties_supported)
def literal_entries(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntryExpr>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry{k, v} <> rest:
      A.cypher_map_entry_expr{k, A.expr_literal{v}} <> literal_entries(rest)

def written_props(m: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match m:
    case Some{A.expr_literal{A.cypher_map{entries}}}:
      Some{A.expr_map{literal_entries(entries)}}
    case _:
      m

def maybe_rest(m: Maybe<&2, A.CypherExpr>, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case None{}:
      values
    case Some{_}:
      List.drop(&2, A.CypherExpr, values, 1n)

def node_exprs(n: A.CypherNodePattern, +rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match n:
    case A.cypher_node_pattern{_, _, properties, predicate}:
      maybe_exprs(properties, maybe_exprs(predicate, rest))

def node_with(n: A.CypherNodePattern, +values: List<&2, A.CypherExpr>) -> A.CypherNodePattern:
  match n:
    case A.cypher_node_pattern{variable, labels, +properties, predicate}:
      A.cypher_node_pattern{variable, labels, written_props(maybe_with(properties, values)), maybe_with(predicate, maybe_rest(properties, values))}

def node_rest(n: A.CypherNodePattern, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match n:
    case A.cypher_node_pattern{_, _, properties, predicate}:
      maybe_rest(predicate, maybe_rest(properties, values))

def rel_exprs(r: A.CypherRelationshipPattern, +rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match r:
    case A.cypher_relationship_pattern{_, _, _, _, properties, predicate}:
      maybe_exprs(properties, maybe_exprs(predicate, rest))

def rel_with(r: A.CypherRelationshipPattern, +values: List<&2, A.CypherExpr>) -> A.CypherRelationshipPattern:
  match r:
    case A.cypher_relationship_pattern{direction, variable, kinds, range, +properties, predicate}:
      A.cypher_relationship_pattern{direction, variable, kinds, range, written_props(maybe_with(properties, values)), maybe_with(predicate, maybe_rest(properties, values))}

def rel_rest(r: A.CypherRelationshipPattern, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match r:
    case A.cypher_relationship_pattern{_, _, _, _, properties, predicate}:
      maybe_rest(predicate, maybe_rest(properties, values))

def segments_exprs(segments: List<&2, A.CypherRelationshipSegment>, +rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{relationship, node} <> more:
      rel_exprs(relationship, node_exprs(node, segments_exprs(more, rest)))

def segments_with(segments: List<&2, A.CypherRelationshipSegment>, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherRelationshipSegment>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{+relationship, +node} <> more:
      +after_rel = rel_rest(relationship, values)
      A.cypher_relationship_segment{rel_with(relationship, values), node_with(node, after_rel)} <> segments_with(more, node_rest(node, after_rel))

def segments_rest(segments: List<&2, A.CypherRelationshipSegment>, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match segments:
    case Nil{}:
      values
    case A.cypher_relationship_segment{+relationship, +node} <> more:
      segments_rest(more, node_rest(node, rel_rest(relationship, values)))

def chain_exprs(chain: A.CypherPatternChain, +rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      node_exprs(start, segments_exprs(segments, rest))

def chain_with(chain: A.CypherPatternChain, +values: List<&2, A.CypherExpr>) -> A.CypherPatternChain:
  match chain:
    case A.cypher_pattern_chain{+start, segments}:
      A.cypher_pattern_chain{node_with(start, values), segments_with(segments, node_rest(start, values))}

def chain_rest(chain: A.CypherPatternChain, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match chain:
    case A.cypher_pattern_chain{+start, segments}:
      segments_rest(segments, node_rest(start, values))

def part_chain(part: A.CypherPatternPart) -> A.CypherPatternChain:
  match part:
    case A.pattern_part_anonymous{chain}:
      chain
    case A.pattern_part_named{_, chain}:
      chain
    case A.pattern_part_shortest{_, _, chain}:
      chain

def part_with(part: A.CypherPatternPart, +values: List<&2, A.CypherExpr>) -> A.CypherPatternPart:
  match part:
    case A.pattern_part_anonymous{chain}:
      A.pattern_part_anonymous{chain_with(chain, values)}
    case A.pattern_part_named{variable, chain}:
      A.pattern_part_named{variable, chain_with(chain, values)}
    case A.pattern_part_shortest{variable, all, chain}:
      A.pattern_part_shortest{variable, all, chain_with(chain, values)}

def parts_exprs(parts: List<&2, A.CypherPatternPart>) -> List<&2, A.CypherExpr>:
  match parts:
    case Nil{}:
      Nil{}
    case part <> rest:
      chain_exprs(part_chain(part), parts_exprs(rest))

def parts_with(parts: List<&2, A.CypherPatternPart>, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherPatternPart>:
  match parts:
    case Nil{}:
      Nil{}
    case +part <> rest:
      part_with(part, values) <> parts_with(rest, chain_rest(part_chain(part), values))

def pattern_exprs(pattern: A.CypherPattern) -> List<&2, A.CypherExpr>:
  match pattern:
    case A.cypher_pattern{parts}:
      parts_exprs(parts)

def pattern_with(pattern: A.CypherPattern, +values: List<&2, A.CypherExpr>) -> A.CypherPattern:
  match pattern:
    case A.cypher_pattern{parts}:
      A.cypher_pattern{parts_with(parts, values)}

# MERGE's ON CREATE / ON MATCH items
def actions_exprs(actions: List<&2, A.CypherMergeAction>) -> List<&2, A.CypherExpr>:
  match actions:
    case Nil{}:
      Nil{}
    case A.merge_on_create{items} <> rest:
      List.append(&2, A.CypherExpr, set_items_values(items), actions_exprs(rest))
    case A.merge_on_match{items} <> rest:
      List.append(&2, A.CypherExpr, set_items_values(items), actions_exprs(rest))

def actions_with(actions: List<&2, A.CypherMergeAction>, +values: List<&2, A.CypherExpr>) -> List<&2, A.CypherMergeAction>:
  match actions:
    case Nil{}:
      Nil{}
    case A.merge_on_create{+items} <> rest:
      A.merge_on_create{set_items_with(items, values)} <> actions_with(rest, List.drop(&2, A.CypherExpr, values, List.length(&2, A.CypherExpr, set_items_values(items))))
    case A.merge_on_match{+items} <> rest:
      A.merge_on_match{set_items_with(items, values)} <> actions_with(rest, List.drop(&2, A.CypherExpr, values, List.length(&2, A.CypherExpr, set_items_values(items))))

def update_exprs(updating: A.CypherUpdatingClause) -> List<&2, A.CypherExpr>:
  match updating:
    case A.clause_set{items}:
      set_items_values(items)
    case A.clause_foreach{_, list, _}:
      [list]
    case A.clause_create{pattern}:
      pattern_exprs(pattern)
    case A.clause_merge{+pattern, actions}:
      List.append(&2, A.CypherExpr, pattern_exprs(pattern), actions_exprs(actions))
    case A.clause_delete{_, expressions}:
      expressions
    case _:
      Nil{}

def update_with_exprs(updating: A.CypherUpdatingClause, +values: List<&2, A.CypherExpr>) -> A.CypherUpdatingClause:
  match updating:
    case A.clause_set{items}:
      A.clause_set{set_items_with(items, values)}
    case A.clause_foreach{variable, _, updates}:
      A.clause_foreach{variable, PX.first_expr(values), updates}
    case A.clause_create{pattern}:
      A.clause_create{pattern_with(pattern, values)}
    case A.clause_merge{+pattern, actions}:
      A.clause_merge{pattern_with(pattern, values), actions_with(actions, List.drop(&2, A.CypherExpr, values, List.length(&2, A.CypherExpr, pattern_exprs(pattern))))}
    case A.clause_delete{detach, _}:
      A.clause_delete{detach, values}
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
  +updating: A.CypherUpdatingClause,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherClausesOut>:
  match rows:
    case Nil{}:
      R.eval_ok{clauses_out{cypher_query_state{db, refresh_rows(List.reverse(&2, List<&2, R.CypherBinding>, acc), db)}, next_id}}
    case row <> rest:
      +env = refresh_env(row, db)
      R.eval_bind(
        List<&2, A.CypherExpr>,
        CypherClausesOut,
        PX.subst_all(~hook, update_exprs(updating), db, env, params, Nil{}),
        values => R.eval_bind(
          UE.CypherUpdateState,
          CypherClausesOut,
          UE.apply_updating_clauses([update_with_exprs(updating, values)], UE.cypher_update_state{db, [env], next_id}, params),
          +state => update_rows_go(~hook, updating, rest, update_state_db(state), update_state_next_id(state), params, List.reverse.go(&2, List<&2, R.CypherBinding>, update_state_rows(state), acc))
        )
      )

# an updating clause: row by row when its expressions hold patterns
def apply_update_by(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  patterned: Bool,
  +updating: A.CypherUpdatingClause,
  state: CypherQueryState,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherClausesOut>:
  match patterned state:
    case True{} cypher_query_state{db, rows}:
      update_rows_go(~hook, updating, rows, db, next_id, params, Nil{})
    case False{} cypher_query_state{db, rows}:
      R.eval_bind(
        UE.CypherUpdateState,
        CypherClausesOut,
        UE.apply_updating_clauses([updating], UE.cypher_update_state{db, rows, next_id}, params),
        +update_state => R.eval_ok{clauses_out{update_state_to_query_state(update_state), update_state_next_id(update_state)}}
      )

def apply_update(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +updating: A.CypherUpdatingClause,
  state: CypherQueryState,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherClausesOut>:
  apply_update_by(~hook, update_has_pattern(updating), updating, state, next_id, params)

def eval_query_clauses_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  clauses: List<&2, A.CypherQueryClause>,
  +state: CypherQueryState,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherClausesOut>:
  match clauses:
    case Nil{}:
      R.eval_ok{clauses_out{state, next_id}}
    case A.clause_reading{A.clause_subquery{+tokens}} <> rest:
      match state:
        case cypher_query_state{db, rows}:
          R.eval_bind(
            A.CypherQuery,
            CypherClausesOut,
            parse_subquery_tokens(tokens),
            query => R.eval_bind(
              CypherClausesOut,
              CypherClausesOut,
              call_subquery_rows(~hook, query, XP.tokens_have_update(tokens), rows, db, next_id, params, Nil{}),
              +out => eval_query_clauses_go(~hook, rest, clauses_out_state(out), clauses_out_next_id(out), params, procedures)
            )
          )
    case A.clause_reading{reading} <> +rest:
      R.eval_bind(
        CypherQueryState,
        CypherClausesOut,
        eval_reading_clause(~hook, reading, unwind_cap(rest), state, params, procedures),
        next_state => eval_query_clauses_go(~hook, rest, next_state, next_id, params, procedures)
      )
    case A.clause_updating{updating} <> rest:
      R.eval_bind(
        CypherClausesOut,
        CypherClausesOut,
        apply_update(~hook, updating, state, next_id, params),
        +out => eval_query_clauses_go(~hook, rest, clauses_out_state(out), clauses_out_next_id(out), params, procedures)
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
      query_scope_go(rest, Bool.pick(List<&2, String>, clause_is_with(clause), clause_scope_names(clause), scope_add_all(clause_scope_names(clause), acc)))

def query_scope_names(clauses: List<&2, A.CypherQueryClause>) -> List<&2, String>:
  query_scope_go(clauses, Nil{})

def finish_query_projection(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  projection: Maybe<&2, A.CypherProjection>,
  +state: CypherQueryState,
  +params: List<&2, R.CypherBinding>,
  +scope: List<&2, String>
) -> R.CypherEval<CypherQueryResult>:
  match projection:
    case Some{selected}:
      match state:
        case cypher_query_state{db, +rows}:
          R.eval_bind(
            PRJ.CypherProjectionResult,
            CypherQueryResult,
            PRJ.evaluate_projection_with_scope_hook(~hook, selected, rows, db, params, scope),
            +result => R.eval_ok{cypher_query_result{db, projection_result_columns(result), projection_result_rows(result)}}
          )
    case None{}:
      empty_query_result_from_state(state)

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
    A.yield_columns(yields)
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
          R.eval_bind(
            PRJ.CypherProjectionResult,
            PX.CypherSubqueryResult,
            PRJ.evaluate_projection_with_scope_hook(~hook, selected, rows, db, params, scope),
            result => R.eval_ok{PX.subquery_result{db, next_id, projected_rows_envs(projection_result_rows(result))}}
          )

def subquery_branch(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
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
      +initial = Bool.pick(List<&2, List<&2, R.CypherBinding>>, Bool.or(correlated, A.clauses_lead_with_with(clauses)), [env], [Nil{}])
      R.eval_bind(
        CypherClausesOut,
        PX.CypherSubqueryResult,
        eval_query_clauses_go(~hook, clauses, cypher_query_state{db, initial}, next_id, params, PR.builtin_procedures()),
        out => subquery_finish(~hook, out, projection, unit_row, query_scope_names(clauses), params)
      )
    case A.query_union{_, _}:
      R.eval_error{R.runtime_unsupported_expression{}}

def subquery_branches(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  branches: List<&2, A.CypherQuery>,
  +correlated: Bool,
  +unit_row: Bool,
  +db: R.CypherDatabase,
  +next_id: U32,
  +params: List<&2, R.CypherBinding>,
  +env: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<PX.CypherSubqueryResult>:
  match branches:
    case Nil{}:
      R.eval_ok{PX.subquery_result{db, next_id, List.reverse(&2, List<&2, R.CypherBinding>, acc)}}
    case branch <> rest:
      R.eval_bind(
        PX.CypherSubqueryResult,
        PX.CypherSubqueryResult,
        subquery_branch(~hook, branch, correlated, unit_row, db, next_id, params, env),
        +result => subquery_branches(~hook, rest, correlated, unit_row, subquery_result_db(result), subquery_result_next_id(result), params, env, List.reverse.go(&2, List<&2, R.CypherBinding>, PX.subquery_result_rows(result), acc))
      )

# UNION ALL keeps every row, UNION removes the duplicates
def subquery_dedup(all: Bool, result: PX.CypherSubqueryResult) -> PX.CypherSubqueryResult:
  match all result:
    case True{} _:
      result
    case False{} PX.subquery_result{db, next_id, rows}:
      PX.subquery_result{db, next_id, dedup_rows_go(rows, Nil{})}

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
      subquery_branch(~hook, query, correlated, unit_row, db, next_id, params, env)
    case A.query_union{branches, +all}:
      R.eval_bind(
        PX.CypherSubqueryResult,
        PX.CypherSubqueryResult,
        subquery_branches(~hook, branches, correlated, unit_row, db, next_id, params, env, Nil{}),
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
# be a closed name, so the depth is unrolled). A subquery nested deeper is an
# error when it is run, never a wrong answer.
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
  query: A.CypherQuery,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryResult>:
  match query:
    case A.query_single{+clauses, projection}:
      +initial : CypherQueryState = cypher_query_state{db, [Nil{}]}
      +fresh_id = R.database_fresh_id(db)
      R.eval_bind(
        CypherClausesOut,
        CypherQueryResult,
        eval_query_clauses_go(~subquery_hook_5, clauses, initial, fresh_id, params, procedures),
        out => finish_query_projection(
          ~subquery_hook_5,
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

# the branches run in turn, each on the graph the one before left (its
# updates stay), and the query's graph is the last one's
def eval_union_branches_go(
  branches: List<&2, A.CypherQuery>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>,
  +columns: List<&2, String>,
  +acc: List<&2, PRJ.CypherProjectedRow>,
  +first: Bool
) -> R.CypherEval<CypherQueryResult>:
  match branches:
    case Nil{}:
      R.eval_ok{cypher_query_result{db, columns, acc}}
    case branch <> rest:
      R.eval_bind(
        CypherQueryResult,
        CypherQueryResult,
        eval_single_query(branch, db, params, procedures),
        +result =>
          +next_columns = Bool.pick(List<&2, String>, first, query_result_columns(result), columns)
          eval_union_branches_go(
            rest,
            query_result_db(result),
            params,
            procedures,
            next_columns,
            List.append(&2, PRJ.CypherProjectedRow, acc, Bool.pick(List<&2, PRJ.CypherProjectedRow>, first, query_result_rows(result), union_align_rows(columns, query_result_rows(result)))),
            False{}
          )
      )

# UNION ALL keeps every row, UNION removes the duplicates
def query_dedup(all: Bool, result: CypherQueryResult) -> CypherQueryResult:
  match all result:
    case True{} _:
      result
    case False{} cypher_query_result{db, columns, rows}:
      cypher_query_result{db, columns, dedup_projected_rows_go(rows, Nil{})}

def eval_query(
  query: A.CypherQuery,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryResult>:
  match query:
    case A.query_single{clauses, projection}:
      eval_single_query(A.query_single{clauses, projection}, db, params, procedures)
    case A.query_union{branches, all}:
      R.eval_bind(
        CypherQueryResult,
        CypherQueryResult,
        eval_union_branches_go(branches, db, params, procedures, Nil{}, Nil{}, True{}),
        result => R.eval_ok{query_dedup(all, result)}
      )

def eval_query_default(
  query: A.CypherQuery,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, PR.CypherProcedure>
) -> R.CypherEval<CypherQueryResult>:
  eval_query(query, db, params, procedures)
