import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./Tokens.bend as T

# Evaluation of EXISTS, pattern expressions, and pattern comprehensions.

# --- Subqueries ----------------------------------------------------------------
# EXISTS { } and COUNT { } hold the tokens between their braces, CALL { } its
# parsed query. They are run by a hook QueryEval supplies (this module cannot run queries):
# hook(db, params, request, env) runs the request in the row env and returns
# the database after it, the next fresh entity id, and the rows it yields (a
# unit CALL subquery, one without RETURN, yields one empty row).
type CypherSubquery is Data:
  subquery_exists{tokens: List<&2, T.CypherToken>}
  subquery_count{tokens: List<&2, T.CypherToken>}
  subquery_call{query: A.CypherQuery, next_id: U32}

type CypherSubqueryResult is Data:
  subquery_result{db: R.CypherDatabase, next_id: U32, rows: List<&2, List<&2, R.CypherBinding>>}

def subquery_result_rows(result: CypherSubqueryResult) -> List<&2, List<&2, R.CypherBinding>>:
  match result:
    case subquery_result{_, _, rows}:
      rows

def subquery_exists_value(result: CypherSubqueryResult) -> A.CypherValue:
  match result:
    case subquery_result{_, _, Nil{}}:
      A.cypher_bool{False{}}
    case _:
      A.cypher_bool{True{}}

def subquery_count_value(result: CypherSubqueryResult) -> A.CypherValue:
  A.cypher_integer{U32.from_nat(List.length(&2, List<&2, R.CypherBinding>, subquery_result_rows(result)))}

def node_names(node: A.CypherNodePattern) -> List<&2, String>:
  match node:
    case A.cypher_node_pattern{variable, _, _, _}:
      match variable:
        case Some{name}:
          [name]
        case None{}:
          Nil{}

def relationship_names(relationship: A.CypherRelationshipPattern) -> List<&2, String>:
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
          node_names(node),
          List.append(&2, String, relationship_names(relationship), acc)
        )
      )

def chain_names(chain: A.CypherPatternChain) -> List<&2, String>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      List.append(&2, String, node_names(start), segment_names_go(segments, Nil{}))

def first_chain(pattern: A.CypherPattern) -> Maybe<&2, A.CypherPatternChain>:
  match pattern:
    case A.cypher_pattern{parts}:
      match parts:
        case Nil{}:
          None{}
        case part <> _:
          match part:
            case A.pattern_part_anonymous{chain}:
              Some{chain}
            case A.pattern_part_named{_, chain}:
              Some{chain}
            case A.pattern_part_shortest{_, _, chain}:
              Some{chain}

type CypherPathMode is Data:
  path_name_mode{
    names: List<&2, String>,
    env: List<&2, R.CypherBinding>,
    acc: List<&2, A.CypherValue>,
  }
  path_binding_mode{
    binding: Maybe<&2, A.CypherValue>,
    names: List<&2, String>,
    env: List<&2, R.CypherBinding>,
    acc: List<&2, A.CypherValue>,
  }

def path_go(
  +fuel: Nat,
  mode: CypherPathMode
) -> List<&2, A.CypherValue>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+next_fuel:
      match mode:
        case path_name_mode{names, +env, +acc}:
          match names:
            case Nil{}:
              List.reverse(&2, A.CypherValue, acc)
            case name <> rest:
              path_go(next_fuel, path_binding_mode{R.env_get(name, env), rest, env, acc})
        case path_binding_mode{binding, +names, +env, +acc}:
          match binding:
            case Some{value}:
              path_go(next_fuel, path_name_mode{names, env, value <> acc})
            case None{}:
              path_go(next_fuel, path_name_mode{names, env, acc})

def path_value_from_chain(
  chain: Maybe<&2, A.CypherPatternChain>,
  env: List<&2, R.CypherBinding>
) -> A.CypherValue:
  match chain:
    case Some{value}:
      A.cypher_path{path_go(1073741824n, path_name_mode{chain_names(value), env, Nil{}})}
    case None{}:
      A.cypher_path{Nil{}}

def path_value(
  pattern: A.CypherPattern,
  env: List<&2, R.CypherBinding>
) -> A.CypherValue:
  path_value_from_chain(first_chain(pattern), env)

def matches_bool(
  matches: List<&2, List<&2, R.CypherBinding>>
) -> A.CypherValue:
  match matches:
    case Nil{}:
      A.cypher_bool{False{}}
    case _:
      A.cypher_bool{True{}}

def eval_exists_pattern(
  pattern: A.CypherPattern,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  E.eval_fold(
    List<&2, List<&2, R.CypherBinding>>,
    R.CypherEval<A.CypherValue>,
    PE.match_pattern(pattern, db, env, params, fuel),
    error => R.eval_error{error},
    matches => R.eval_ok{matches_bool(matches)}
  )

def predicate_is_true(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_bool{True{}}:
      True{}
    case _:
      False{}

# a match, not a Bool.pick: compiled code evaluates both arguments of a pick
def project_kept(
  keep: Bool,
  +projection: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match keep:
    case True{}:
      E.eval_fold(
        A.CypherValue,
        R.CypherEval<List<&2, A.CypherValue>>,
        E.eval(projection, db, env, params, fuel),
        error => R.eval_error{error},
        projected => R.eval_ok{projected <> acc}
      )
    case False{}:
      R.eval_ok{acc}

def project_pattern_matches_go(
  +fuel: Nat,
  matches: List<&2, List<&2, R.CypherBinding>>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +projection: A.CypherExpr,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match matches:
        case Nil{}:
          R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
        case +env <> +rest:
          match where_expr:
            case None{}:
              E.eval_fold(
                A.CypherValue,
                R.CypherEval<List<&2, A.CypherValue>>,
                E.eval(projection, db, env, params, next_fuel),
                error => R.eval_error{error},
                value => project_pattern_matches_go(
                  next_fuel,
                  rest,
                  where_expr,
                  projection,
                  db,
                  params,
                  value <> acc
                )
              )
            case Some{expr}:
              E.eval_fold(
                A.CypherValue,
                R.CypherEval<List<&2, A.CypherValue>>,
                E.eval(expr, db, env, params, next_fuel),
                error => R.eval_error{error},
                value =>
                  E.eval_fold(
                      List<&2, A.CypherValue>,
                      R.CypherEval<List<&2, A.CypherValue>>,
                      project_kept(predicate_is_true(value), projection, db, env, params, next_fuel, acc),
                      error => R.eval_error{error},
                      kept => project_pattern_matches_go(next_fuel, rest, where_expr, projection, db, params, kept)
                    )
              )

def eval_pattern_comprehension(
  pattern: A.CypherPattern,
  where_expr: Maybe<&2, A.CypherExpr>,
  projection: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  E.eval_fold(
    List<&2, List<&2, R.CypherBinding>>,
    R.CypherEval<A.CypherValue>,
    PE.match_pattern(pattern, db, env, params, fuel),
    error => R.eval_error{error},
    matches =>
      E.eval_fold(
        List<&2, A.CypherValue>,
        R.CypherEval<A.CypherValue>,
        project_pattern_matches_go(fuel, matches, where_expr, projection, db, params, Nil{}),
        error => R.eval_error{error},
        values => R.eval_ok{A.cypher_list{values}}
      )
  )

def eval_pattern_paths_go(
  +pattern: A.CypherPattern,
  matches: List<&2, List<&2, R.CypherBinding>>,
  +acc: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match matches:
    case Nil{}:
      List.reverse(&2, A.CypherValue, acc)
    case env <> rest:
      eval_pattern_paths_go(pattern, rest, path_value(pattern, env) <> acc)

# A pattern in a boolean position (a WHERE, or under AND / OR / XOR / NOT there)
# is an existence test: WHERE (n)-->() keeps n when some path matches.
def predicate_patterns(e: A.CypherExpr) -> A.CypherExpr:
  match e:
    case A.expr_pattern{pattern}:
      A.expr_exists{pattern}
    case A.expr_binary{A.binary_and{}, left, right}:
      A.expr_binary{A.binary_and{}, predicate_patterns(left), predicate_patterns(right)}
    case A.expr_binary{A.binary_or{}, left, right}:
      A.expr_binary{A.binary_or{}, predicate_patterns(left), predicate_patterns(right)}
    case A.expr_binary{A.binary_xor{}, left, right}:
      A.expr_binary{A.binary_xor{}, predicate_patterns(left), predicate_patterns(right)}
    case A.expr_unary{A.unary_not{}, arg}:
      A.expr_unary{A.unary_not{}, predicate_patterns(arg)}
    case _:
      e

def eval_pattern_expression(
  expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match expr:
    case A.expr_exists{pattern}:
      eval_exists_pattern(pattern, db, env, params, fuel)
    case A.expr_pattern{+pattern}:
      E.eval_fold(
        List<&2, List<&2, R.CypherBinding>>,
        R.CypherEval<A.CypherValue>,
        PE.match_pattern(pattern, db, env, params, fuel),
        error => R.eval_error{error},
        matches => R.eval_ok{A.cypher_list{eval_pattern_paths_go(pattern, matches, Nil{})}}
      )
    case A.expr_pattern_comprehension{_, pattern, where_expr, projection}:
      eval_pattern_comprehension(pattern, where_expr, projection, db, env, params, fuel)
    case _:
      E.eval(expr, db, env, params, fuel)

# --- shortestPath(pattern) / allShortestPaths(pattern) as expressions ----------------
# The pattern's paths in the row (its first part, as a shortestPath part bound
# to a hidden name), then the shortest: a path or null, or all of them in a list.

def shortest_call_kind(+name: String, +args: List<&2, A.CypherExpr>) -> Maybe<&2, Bool>:
  match args:
    case [A.expr_pattern{_}]:
      +lower = String.to_lower(name)
      Bool.pick(
        Maybe<&2, Bool>,
        String.eq(lower, "shortestpath"),
        Some{False{}},
        Bool.pick(Maybe<&2, Bool>, String.eq(lower, "allshortestpaths"), Some{True{}}, None{})
      )
    case _:
      None{}

def maybe_bool_is_some(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def is_shortest_call(+name: String, +args: List<&2, A.CypherExpr>) -> Bool:
  maybe_bool_is_some(shortest_call_kind(name, args))

def shortest_call_pattern(+all: Bool, chain: Maybe<&2, A.CypherPatternChain>) -> A.CypherPattern:
  match chain:
    case None{}:
      A.cypher_pattern{Nil{}}
    case Some{value}:
      A.cypher_pattern{[A.pattern_part_shortest{Some{PE.shortest_path_name()}, all, value}]}

def maybe_expr_values(m: Maybe<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match m:
    case None{}:
      Nil{}
    case Some{x}:
      [x]

def shortest_paths_of(rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, A.CypherValue>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> rest:
      List.append(&2, A.CypherValue, maybe_expr_values(R.env_get(PE.shortest_path_name(), row)), shortest_paths_of(rest))


def shortest_call_value(+all: Bool, paths: List<&2, A.CypherValue>) -> A.CypherValue:
  match all:
    case True{}:
      A.cypher_list{paths}
    case False{}:
      match paths:
        case Nil{}:
          A.cypher_null{}
        case path <> _:
          path

def eval_shortest_call(
  kind: Maybe<&2, Bool>,
  args: List<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match kind args:
    case Some{+all} A.expr_pattern{pattern} <> _:
      +shortest = shortest_call_pattern(all, first_chain(pattern))
      E.eval_fold(
        List<&2, List<&2, R.CypherBinding>>,
        R.CypherEval<A.CypherValue>,
        PE.match_pattern(shortest, db, env, params, fuel),
        error => R.eval_error{error},
        rows => R.eval_ok{shortest_call_value(all, shortest_paths_of(PE.keep_shortest(shortest, rows)))}
      )
    case _ _:
      R.eval_error{R.runtime_unsupported_pattern{}}

# --- Patterns nested in expressions ------------------------------------------
# ExprEval cannot match patterns (PatternEval imports it), so an expression
# that holds a pattern is first rewritten here, in the row's environment:
# each pattern (a predicate, EXISTS, or a pattern comprehension) becomes the
# literal it evaluates to. Inside a list comprehension or quantifier whose
# body holds a pattern, the list is walked here, element by element.

def expr_is_pattern(e: A.CypherExpr) -> Bool:
  match e:
    case A.expr_pattern{_}:
      True{}
    case A.expr_exists{_}:
      True{}
    case A.expr_pattern_comprehension{_, _, _, _}:
      True{}
    case A.expr_exists_subquery{_}:
      True{}
    case A.expr_count_subquery{_}:
      True{}
    case _:
      False{}

def maybe_expr_list(m: Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case None{}:
      Nil{}
    case Some{x}:
      [x]

def case_branch_children(branches: List<&2, A.CypherCaseBranch>) -> List<&2, A.CypherExpr>:
  match branches:
    case Nil{}:
      Nil{}
    case A.cypher_case_branch{input, when, then} <> rest:
      List.append(&2, A.CypherExpr, maybe_expr_list(input), when <> then <> case_branch_children(rest))

def map_entry_values(entries: List<&2, A.CypherMapEntryExpr>) -> List<&2, A.CypherExpr>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry_expr{_, value} <> rest:
      value <> map_entry_values(rest)

def expr_children(e: A.CypherExpr) -> List<&2, A.CypherExpr>:
  match e:
    case A.expr_property{base, _}:
      [base]
    case A.expr_label_test{base, _}:
      [base]
    case A.expr_index{base, index}:
      [base, index]
    case A.expr_slice{base, start, end, step}:
      base <> List.append(&2, A.CypherExpr, maybe_expr_list(start), List.append(&2, A.CypherExpr, maybe_expr_list(end), maybe_expr_list(step)))
    case A.expr_unary{_, arg}:
      [arg]
    case A.expr_binary{_, left, right}:
      [left, right]
    case A.expr_function{_, args, _}:
      args
    case A.expr_case{input, branches, fallback}:
      List.append(&2, A.CypherExpr, maybe_expr_list(input), List.append(&2, A.CypherExpr, maybe_expr_list(fallback), case_branch_children(branches)))
    case A.expr_list{items}:
      items
    case A.expr_map{items}:
      map_entry_values(items)
    case A.expr_list_comprehension{_, list, where_expr, projection}:
      list <> List.append(&2, A.CypherExpr, maybe_expr_list(where_expr), [projection])
    case A.expr_quantifier{_, _, list, where_expr}:
      [list, where_expr]
    case A.expr_reduce{_, init, _, list, expression}:
      [init, list, expression]
    case _:
      Nil{}

def has_pattern_go(+fuel: Nat, todo: List<&2, A.CypherExpr>) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+next_fuel:
      match todo:
        case Nil{}:
          False{}
        case +e <> rest:
          Bool.pick(Bool, expr_is_pattern(e), True{}, has_pattern_go(next_fuel, List.append(&2, A.CypherExpr, expr_children(e), rest)))

def has_pattern(e: A.CypherExpr) -> Bool:
  has_pattern_go(1073741824n, [e])

def maybe_has_pattern(m: Maybe<&2, A.CypherExpr>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      has_pattern(x)

def first_expr(list: List<&2, A.CypherExpr>) -> A.CypherExpr:
  match list:
    case Nil{}:
      A.expr_literal{A.cypher_null{}}
    case x <> _:
      x

def second_expr(list: List<&2, A.CypherExpr>) -> A.CypherExpr:
  match list:
    case _ <> rest:
      first_expr(rest)
    case Nil{}:
      A.expr_literal{A.cypher_null{}}

# --- Rebuilding an expression from rewritten children ---------------------------
# expr_with_children(e, children) is e with its expr_children replaced, in order.

def maybe_take(+m: Maybe<&2, A.CypherExpr>, +list: List<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match m:
    case None{}:
      None{}
    case Some{_}:
      Some{first_expr(list)}

def maybe_drop(m: Maybe<&2, A.CypherExpr>, +list: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case None{}:
      list
    case Some{_}:
      List.drop(&2, A.CypherExpr, list, 1n)

def case_branches_with(branches: List<&2, A.CypherCaseBranch>, +list: List<&2, A.CypherExpr>) -> List<&2, A.CypherCaseBranch>:
  match branches:
    case Nil{}:
      Nil{}
    case A.cypher_case_branch{+input, _, _} <> rest:
      +after_input = maybe_drop(input, list)
      A.cypher_case_branch{maybe_take(input, list), first_expr(after_input), second_expr(after_input)} <> case_branches_with(rest, List.drop(&2, A.CypherExpr, after_input, 2n))

def map_entries_with(entries: List<&2, A.CypherMapEntryExpr>, +list: List<&2, A.CypherExpr>) -> List<&2, A.CypherMapEntryExpr>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry_expr{key, _} <> rest:
      A.cypher_map_entry_expr{key, first_expr(list)} <> map_entries_with(rest, List.drop(&2, A.CypherExpr, list, 1n))

def branches_after_fallback(branches: List<&2, A.CypherCaseBranch>, fallback: Maybe<&2, A.CypherExpr>, +list: List<&2, A.CypherExpr>) -> List<&2, A.CypherCaseBranch>:
  case_branches_with(branches, maybe_drop(fallback, list))

def expr_with_children(+e: A.CypherExpr, +children: List<&2, A.CypherExpr>) -> A.CypherExpr:
  match e:
    case A.expr_property{_, name}:
      A.expr_property{first_expr(children), name}
    case A.expr_label_test{_, label}:
      A.expr_label_test{first_expr(children), label}
    case A.expr_index{_, _}:
      A.expr_index{first_expr(children), second_expr(children)}
    case A.expr_slice{_, +start, +end, step}:
      +rest0 = List.drop(&2, A.CypherExpr, children, 1n)
      +rest1 = maybe_drop(start, rest0)
      +rest2 = maybe_drop(end, rest1)
      A.expr_slice{first_expr(children), maybe_take(start, rest0), maybe_take(end, rest1), maybe_take(step, rest2)}
    case A.expr_unary{op, _}:
      A.expr_unary{op, first_expr(children)}
    case A.expr_binary{op, _, _}:
      A.expr_binary{op, first_expr(children), second_expr(children)}
    case A.expr_function{name, _, distinct}:
      A.expr_function{name, children, distinct}
    case A.expr_case{+input, branches, +fallback}:
      +rest0 = maybe_drop(input, children)
      A.expr_case{maybe_take(input, children), branches_after_fallback(branches, fallback, rest0), maybe_take(fallback, rest0)}
    case A.expr_list{_}:
      A.expr_list{children}
    case A.expr_map{items}:
      A.expr_map{map_entries_with(items, children)}
    case _:
      e

type CypherSubstMode is Data:
  # one expression: the result is [its rewrite]
  subst_expr{e: A.CypherExpr, env: List<&2, R.CypherBinding>}
  # a list of expressions: the result is their rewrites
  subst_args{todo: List<&2, A.CypherExpr>, env: List<&2, R.CypherBinding>, acc: List<&2, A.CypherExpr>}
  # a comprehension's elements: the result is [a literal list of the kept projections]
  subst_elems{
    variable: String,
    items: List<&2, A.CypherValue>,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
    env: List<&2, R.CypherBinding>,
    acc: List<&2, A.CypherValue>,
  }
  # a pattern comprehension's matches: the result is [a literal list of the kept projections]
  subst_rows{
    rows: List<&2, List<&2, R.CypherBinding>>,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
    acc: List<&2, A.CypherValue>,
  }
  subst_row_after{
    keep: R.CypherEval<A.CypherValue>,
    row: List<&2, R.CypherBinding>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
    acc: List<&2, A.CypherValue>,
  }
  # tasks for one kept element, row or pattern argument: the Bool.picks above
  # choose a task (data), so compiled code evaluates only the chosen one
  subst_arg_pattern{e: A.CypherExpr, rest: List<&2, A.CypherExpr>, env: List<&2, R.CypherBinding>, acc: List<&2, A.CypherExpr>}
  subst_elem_project{
    variable: String,
    item: A.CypherValue,
    items: List<&2, A.CypherValue>,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
    env: List<&2, R.CypherBinding>,
    acc: List<&2, A.CypherValue>,
  }
  subst_row_project{
    row: List<&2, R.CypherBinding>,
    rows: List<&2, List<&2, R.CypherBinding>>,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
    acc: List<&2, A.CypherValue>,
  }
  # the same, the WHERE of the current element already evaluated
  subst_elem_after{
    keep: R.CypherEval<A.CypherValue>,
    variable: String,
    item: A.CypherValue,
    items: List<&2, A.CypherValue>,
    where_expr: Maybe<&2, A.CypherExpr>,
    projection: A.CypherExpr,
    env: List<&2, R.CypherBinding>,
    acc: List<&2, A.CypherValue>,
  }

def where_or_true(m: Maybe<&2, A.CypherExpr>) -> A.CypherExpr:
  match m:
    case None{}:
      A.expr_literal{A.cypher_bool{True{}}}
    case Some{x}:
      x

def subst_list_value(+value: A.CypherValue) -> R.CypherEval<List<&2, A.CypherValue>>:
  match value:
    case A.cypher_list{items}:
      R.eval_ok{items}
    case A.cypher_null{}:
      R.eval_ok{Nil{}}
    case _:
      R.eval_error{R.runtime_type_error{"list", R.value_type(value)}}

def subst_keep(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_bool{True{}}:
      True{}
    case _:
      False{}

# hook(db, params, tokens, env): runs EXISTS { tokens } in the row (QueryEval supplies it)
def subst_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  +fuel: Nat,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  mode: CypherSubstMode
) -> R.CypherEval<List<&2, A.CypherExpr>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match mode:
        case subst_args{todo, +env, +acc}:
          match todo:
            case Nil{}:
              R.eval_ok{List.reverse(&2, A.CypherExpr, acc)}
            case +e <> +rest:
              # only an argument holding a pattern is rewritten
              subst_go(
                ~hook,
                next_fuel,
                db,
                params,
                Bool.pick(CypherSubstMode, has_pattern(e), subst_arg_pattern{e, rest, env, acc}, subst_args{rest, env, e <> acc})
              )
        case subst_elems{+variable, items, +where_expr, +projection, +env, +acc}:
          match items:
            case Nil{}:
              R.eval_ok{[A.expr_literal{A.cypher_list{List.reverse(&2, A.CypherValue, acc)}}]}
            case +item <> rest:
              +item_env : List<&2, R.CypherBinding> = R.binding(variable, item) <> env
              +keep = E.eval_fold(
                List<&2, A.CypherExpr>,
                R.CypherEval<A.CypherValue>,
                subst_go(~hook, next_fuel, db, params, subst_args{[where_or_true(where_expr)], item_env, Nil{}}),
                error => R.eval_error{error},
                done => E.eval(first_expr(done), db, item_env, params, next_fuel)
              )
              subst_go(~hook, next_fuel, db, params, subst_elem_after{keep, variable, item, rest, where_expr, projection, env, acc})
        case subst_elem_after{keep, +variable, +item, +items, +where_expr, +projection, +env, +acc}:
          match keep:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{+kept}:
              subst_go(
                ~hook,
                next_fuel,
                db,
                params,
                Bool.pick(
                  CypherSubstMode,
                  subst_keep(kept),
                  subst_elem_project{variable, item, items, where_expr, projection, env, acc},
                  subst_elems{variable, items, where_expr, projection, env, acc}
                )
              )
        case subst_rows{rows, +where_expr, +projection, +acc}:
          match rows:
            case Nil{}:
              R.eval_ok{[A.expr_literal{A.cypher_list{List.reverse(&2, A.CypherValue, acc)}}]}
            case +row <> rest:
              +keep = E.eval_fold(
                List<&2, A.CypherExpr>,
                R.CypherEval<A.CypherValue>,
                subst_go(~hook, next_fuel, db, params, subst_args{[where_or_true(where_expr)], row, Nil{}}),
                error => R.eval_error{error},
                done => E.eval(first_expr(done), db, row, params, next_fuel)
              )
              subst_go(~hook, next_fuel, db, params, subst_row_after{keep, row, rest, where_expr, projection, acc})
        case subst_row_after{keep, +row, +rows, +where_expr, +projection, +acc}:
          match keep:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{+kept}:
              subst_go(
                ~hook,
                next_fuel,
                db,
                params,
                Bool.pick(
                  CypherSubstMode,
                  subst_keep(kept),
                  subst_row_project{row, rows, where_expr, projection, acc},
                  subst_rows{rows, where_expr, projection, acc}
                )
              )
        case subst_arg_pattern{+e, +rest, +env, +acc}:
          E.eval_fold(
            List<&2, A.CypherExpr>,
            R.CypherEval<List<&2, A.CypherExpr>>,
            subst_go(~hook, next_fuel, db, params, subst_expr{e, env}),
            error => R.eval_error{error},
            done => subst_go(~hook, next_fuel, db, params, subst_args{rest, env, first_expr(done) <> acc})
          )
        case subst_elem_project{+variable, +item, +items, +where_expr, +projection, +env, +acc}:
          +item_env : List<&2, R.CypherBinding> = R.binding(variable, item) <> env
          E.eval_fold( List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{[projection], item_env, Nil{}}), error => R.eval_error{error}, done => E.eval_fold( A.CypherValue, R.CypherEval<List<&2, A.CypherExpr>>, E.eval(first_expr(done), db, item_env, params, next_fuel), error => R.eval_error{error}, value => subst_go(~hook, next_fuel, db, params, subst_elems{variable, items, where_expr, projection, env, value <> acc}) ) )
        case subst_row_project{+row, +rows, +where_expr, +projection, +acc}:
          E.eval_fold( List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{[projection], row, Nil{}}), error => R.eval_error{error}, done => E.eval_fold( A.CypherValue, R.CypherEval<List<&2, A.CypherExpr>>, E.eval(first_expr(done), db, row, params, next_fuel), error => R.eval_error{error}, value => subst_go(~hook, next_fuel, db, params, subst_rows{rows, where_expr, projection, value <> acc}) ) )
        case subst_expr{+e, +env}:
          match e:
            case A.expr_pattern{_}:
              E.eval_fold(A.CypherValue, R.CypherEval<List<&2, A.CypherExpr>>, eval_pattern_expression(e, db, env, params, next_fuel), error => R.eval_error{error}, value => R.eval_ok{[A.expr_literal{value}]})
            case A.expr_exists{_}:
              E.eval_fold(A.CypherValue, R.CypherEval<List<&2, A.CypherExpr>>, eval_pattern_expression(e, db, env, params, next_fuel), error => R.eval_error{error}, value => R.eval_ok{[A.expr_literal{value}]})
            # a comprehension whose WHERE or projection holds a pattern walks its matches here
            case A.expr_pattern_comprehension{_, +pattern, +where_expr, +projection}:
              Bool.pick(
                R.CypherEval<List<&2, A.CypherExpr>>,
                Bool.or(maybe_has_pattern(where_expr), has_pattern(projection)),
                E.eval_fold(
                  List<&2, List<&2, R.CypherBinding>>,
                  R.CypherEval<List<&2, A.CypherExpr>>,
                  PE.match_pattern(pattern, db, env, params, next_fuel),
                  error => R.eval_error{error},
                  matches => subst_go(~hook, next_fuel, db, params, subst_rows{matches, where_expr, projection, Nil{}})
                ),
                E.eval_fold(A.CypherValue, R.CypherEval<List<&2, A.CypherExpr>>, eval_pattern_comprehension(pattern, where_expr, projection, db, env, params, next_fuel), error => R.eval_error{error}, value => R.eval_ok{[A.expr_literal{value}]})
              )
            case A.expr_exists_subquery{tokens}:
              E.eval_fold(CypherSubqueryResult, R.CypherEval<List<&2, A.CypherExpr>>, hook(db, params, subquery_exists{tokens}, env), error => R.eval_error{error}, result => R.eval_ok{[A.expr_literal{subquery_exists_value(result)}]})
            case A.expr_count_subquery{tokens}:
              E.eval_fold(CypherSubqueryResult, R.CypherEval<List<&2, A.CypherExpr>>, hook(db, params, subquery_count{tokens}, env), error => R.eval_error{error}, result => R.eval_ok{[A.expr_literal{subquery_count_value(result)}]})
            case A.expr_unary{op, arg}:
              E.eval_fold(List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{[arg], env, Nil{}}), error => R.eval_error{error}, done => R.eval_ok{[A.expr_unary{op, first_expr(done)}]})
            case A.expr_binary{op, left, right}:
              E.eval_fold(List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{[left, right], env, Nil{}}), error => R.eval_error{error}, +done => R.eval_ok{[A.expr_binary{op, first_expr(done), second_expr(done)}]})
            case A.expr_property{base, name}:
              E.eval_fold(List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{[base], env, Nil{}}), error => R.eval_error{error}, done => R.eval_ok{[A.expr_property{first_expr(done), name}]})
            case A.expr_index{base, index}:
              E.eval_fold(List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{[base, index], env, Nil{}}), error => R.eval_error{error}, +done => R.eval_ok{[A.expr_index{first_expr(done), second_expr(done)}]})
            case A.expr_function{+name, +args, distinct}:
              Bool.pick(
                R.CypherEval<List<&2, A.CypherExpr>>,
                is_shortest_call(name, args),
                E.eval_fold(A.CypherValue, R.CypherEval<List<&2, A.CypherExpr>>, eval_shortest_call(shortest_call_kind(name, args), args, db, env, params, next_fuel), error => R.eval_error{error}, value => R.eval_ok{[A.expr_literal{value}]}),
                E.eval_fold(List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{args, env, Nil{}}), error => R.eval_error{error}, done => R.eval_ok{[A.expr_function{name, done, distinct}]})
              )
            case A.expr_list{items}:
              E.eval_fold(List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{items, env, Nil{}}), error => R.eval_error{error}, done => R.eval_ok{[A.expr_list{done}]})
            # the initial value and the list (patterns in the expression itself are not supported)
            case A.expr_reduce{accumulator, init, variable, list, expression}:
              E.eval_fold(List<&2, A.CypherExpr>, R.CypherEval<List<&2, A.CypherExpr>>, subst_go(~hook, next_fuel, db, params, subst_args{[init, list], env, Nil{}}), error => R.eval_error{error}, +done => R.eval_ok{[A.expr_reduce{accumulator, first_expr(done), variable, second_expr(done), expression}]})
            case A.expr_list_comprehension{variable, list, where_expr, projection}:
              E.eval_fold(
                List<&2, A.CypherExpr>,
                R.CypherEval<List<&2, A.CypherExpr>>,
                subst_go(~hook, next_fuel, db, params, subst_args{[list], env, Nil{}}),
                error => R.eval_error{error},
                done => E.eval_fold(
                  A.CypherValue,
                  R.CypherEval<List<&2, A.CypherExpr>>,
                  E.eval(first_expr(done), db, env, params, next_fuel),
                  error => R.eval_error{error},
                  list_value => E.eval_fold(
                    List<&2, A.CypherValue>,
                    R.CypherEval<List<&2, A.CypherExpr>>,
                    subst_list_value(list_value),
                    error => R.eval_error{error},
                    items => subst_go(~hook, next_fuel, db, params, subst_elems{variable, items, where_expr, projection, env, Nil{}})
                  )
                )
              )
            # kind(x IN list WHERE p): the predicate's value for each element, then the
            # quantifier over those values (kind(x IN [p1, p2, ...] WHERE x))
            case A.expr_quantifier{kind, +variable, list, where_expr}:
              E.eval_fold(
                List<&2, A.CypherExpr>,
                R.CypherEval<List<&2, A.CypherExpr>>,
                subst_go(~hook, next_fuel, db, params, subst_args{[list], env, Nil{}}),
                error => R.eval_error{error},
                done => E.eval_fold(
                  A.CypherValue,
                  R.CypherEval<List<&2, A.CypherExpr>>,
                  E.eval(first_expr(done), db, env, params, next_fuel),
                  error => R.eval_error{error},
                  list_value => E.eval_fold(
                    List<&2, A.CypherValue>,
                    R.CypherEval<List<&2, A.CypherExpr>>,
                    subst_list_value(list_value),
                    error => R.eval_error{error},
                    items => E.eval_fold(
                      List<&2, A.CypherExpr>,
                      R.CypherEval<List<&2, A.CypherExpr>>,
                      subst_go(~hook, next_fuel, db, params, subst_elems{variable, items, None{}, where_expr, env, Nil{}}),
                      error => R.eval_error{error},
                      values => R.eval_ok{[A.expr_quantifier{kind, variable, first_expr(values), A.expr_variable{variable}}]}
                    )
                  )
                )
              )
            # any other expression: its children rewritten (CASE, maps, slices, ...)
            case _:
              Bool.pick(
                R.CypherEval<List<&2, A.CypherExpr>>,
                has_pattern(e),
                E.eval_fold(
                  List<&2, A.CypherExpr>,
                  R.CypherEval<List<&2, A.CypherExpr>>,
                  subst_go(~hook, next_fuel, db, params, subst_args{expr_children(e), env, Nil{}}),
                  error => R.eval_error{error},
                  done => R.eval_ok{[expr_with_children(e, done)]}
                ),
                R.eval_ok{[e]}
              )

# Evaluate an expression that may hold patterns anywhere inside it.
def eval_expression_with(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  +expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    has_pattern(expr),
    E.eval_fold(
      List<&2, A.CypherExpr>,
      R.CypherEval<A.CypherValue>,
      subst_go(~hook, 1073741824n, db, params, subst_expr{expr, env}),
      error => R.eval_error{error},
      done => eval_pattern_expression(first_expr(done), db, env, params, fuel)
    ),
    eval_pattern_expression(expr, db, env, params, fuel)
  )

# where no query runner is at hand (a projection), EXISTS { ... } is unsupported
def no_subquery_hook(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<CypherSubqueryResult>:
  R.eval_error{R.runtime_unsupported_pattern{}}

def eval_expression(
  +expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  eval_expression_with(~no_subquery_hook, expr, db, env, params, fuel)

# --- Laws --------------------------------------------------------------------

def path_pattern() -> A.CypherPattern:
  A.cypher_pattern{
    [A.pattern_part_anonymous{
      A.cypher_pattern_chain{
        A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
        [
          A.cypher_relationship_segment{
            A.cypher_relationship_pattern{
              A.direction_right{},
              Some{"r"},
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

def path_database() -> R.CypherDatabase:
  R.cypher_database{
    [
      A.cypher_node_value{"a", Nil{}, Nil{}},
      A.cypher_node_value{"b", Nil{}, Nil{}},
    ],
    [A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}],
  }

law exists_pattern_is_boolean:
  {eval_pattern_expression(
    A.expr_exists{path_pattern()},
    path_database(),
    Nil{},
    Nil{},
    256n
  ) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def exists_pattern_is_boolean():
  {==}

law pattern_comprehension_projects_matches:
  {eval_pattern_expression(
    A.expr_pattern_comprehension{
      "p",
      path_pattern(),
      None{},
      A.expr_variable{"b"},
    },
    path_database(),
    Nil{},
    Nil{},
    256n
  ) == R.eval_ok{A.cypher_list{
    [A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}]
  }} : R.CypherEval<A.CypherValue>}

def pattern_comprehension_projects_matches():
  {==}

law pattern_expression_returns_paths:
  {eval_pattern_expression(
    A.expr_pattern{path_pattern()},
    path_database(),
    Nil{},
    Nil{},
    256n
  ) == R.eval_ok{A.cypher_list{
    [A.cypher_path{
      [
        A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}},
        A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}},
      ]
    }]
  }} : R.CypherEval<A.CypherValue>}

def pattern_expression_returns_paths():
  {==}

# patterns under CASE are rewritten too
law case_branch_pattern_comprehension:
  {eval_expression(
    A.expr_case{
      None{},
      [A.cypher_case_branch{None{}, A.expr_literal{A.cypher_bool{True{}}}, A.expr_pattern_comprehension{"", path_pattern(), None{}, A.expr_variable{"b"}}}],
      Some{A.expr_list{Nil{}}},
    },
    path_database(),
    Nil{},
    Nil{},
    256n
  ) == R.eval_ok{A.cypher_list{[A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}]}} : R.CypherEval<A.CypherValue>}

def case_branch_pattern_comprehension():
  {==}

# a subquery's value comes from the hook's rows: COUNT counts them, EXISTS tests them
def two_rows_hook(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<CypherSubqueryResult>:
  R.eval_ok{subquery_result{db, 0, [Nil{}, Nil{}]}}

law subquery_values_come_from_the_hook:
  {[
    eval_expression_with(~two_rows_hook, A.expr_binary{A.binary_add{}, A.expr_count_subquery{Nil{}}, A.expr_literal{A.cypher_integer{1}}}, path_database(), Nil{}, Nil{}, 256n),
    eval_expression_with(~two_rows_hook, A.expr_list{[A.expr_exists_subquery{Nil{}}]}, path_database(), Nil{}, Nil{}, 256n)
  ] == [
    R.eval_ok{A.cypher_integer{3}},
    R.eval_ok{A.cypher_list{[A.cypher_bool{True{}}]}}
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def subquery_values_come_from_the_hook():
  {==}
