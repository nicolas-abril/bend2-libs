import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE

# Evaluation of EXISTS, pattern expressions, and pattern comprehensions.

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
                  Bool.pick(
                    R.CypherEval<List<&2, A.CypherValue>>,
                    predicate_is_true(value),
                    E.eval_fold(
                      A.CypherValue,
                      R.CypherEval<List<&2, A.CypherValue>>,
                      E.eval(projection, db, env, params, next_fuel),
                      error => R.eval_error{error},
                      projected => project_pattern_matches_go(
                        next_fuel,
                        rest,
                        where_expr,
                        projection,
                        db,
                        params,
                        projected <> acc
                      )
                    ),
                    project_pattern_matches_go(
                      next_fuel,
                      rest,
                      where_expr,
                      projection,
                      db,
                      params,
                      acc
                    )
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
