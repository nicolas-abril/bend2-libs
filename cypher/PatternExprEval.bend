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
  A.int(U32.from_nat(List.length(&2, List<&2, R.CypherBinding>, subquery_result_rows(result))))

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
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(
    List<&2, List<&2, R.CypherBinding>>,
    A.CypherValue,
    PE.match_pattern(pattern, db, env, params),
    matches => R.eval_ok{matches_bool(matches)}
  )

def project_kept(
  keep: Bool,
  +projection: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match keep:
    case True{}:
      R.eval_bind(
        A.CypherValue,
        List<&2, A.CypherValue>,
        E.eval(projection, db, env, params),
        projected => R.eval_ok{projected <> acc}
      )
    case False{}:
      R.eval_ok{acc}

def project_pattern_matches_go(
  matches: List<&2, List<&2, R.CypherBinding>>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +projection: A.CypherExpr,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match matches:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case +env <> +rest:
      match where_expr:
        case None{}:
          R.eval_bind(
            A.CypherValue,
            List<&2, A.CypherValue>,
            E.eval(projection, db, env, params),
            value => project_pattern_matches_go(
              rest,
              where_expr,
              projection,
              db,
              params,
              value <> acc
            )
          )
        case Some{expr}:
          R.eval_bind(
            A.CypherValue,
            List<&2, A.CypherValue>,
            E.eval(expr, db, env, params),
            value =>
              R.eval_bind(
                  List<&2, A.CypherValue>,
                  List<&2, A.CypherValue>,
                  project_kept(R.value_is_true(value), projection, db, env, params, acc),
                  kept => project_pattern_matches_go(rest, where_expr, projection, db, params, kept)
                )
          )

def eval_pattern_comprehension(
  pattern: A.CypherPattern,
  where_expr: Maybe<&2, A.CypherExpr>,
  projection: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(
    List<&2, List<&2, R.CypherBinding>>,
    A.CypherValue,
    PE.match_pattern(pattern, db, env, params),
    matches =>
      R.eval_bind(
        List<&2, A.CypherValue>,
        A.CypherValue,
        project_pattern_matches_go(matches, where_expr, projection, db, params, Nil{}),
        values => R.eval_ok{A.cypher_list{values}}
      )
  )

# A pattern is a proposition: where one is evaluated, it is whether it has a
# match, as exists(pattern) is. Where it may stand (an operand of NOT, AND,
# OR, XOR, a WHERE, a CASE's condition) is checked before any evaluation, by
# Semantic.sx; everywhere else it has no value and the query is refused.
def eval_pattern_expression(
  expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match expr:
    case A.expr_exists{pattern}:
      eval_exists_pattern(pattern, db, env, params)
    case A.expr_pattern{pattern}:
      eval_exists_pattern(pattern, db, env, params)
    case A.expr_pattern_comprehension{_, pattern, where_expr, projection}:
      eval_pattern_comprehension(pattern, where_expr, projection, db, env, params)
    case _:
      E.eval(expr, db, env, params)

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
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match kind args:
    case Some{+all} A.expr_pattern{pattern} <> _:
      +shortest = shortest_call_pattern(all, first_chain(pattern))
      R.eval_bind(
        List<&2, List<&2, R.CypherBinding>>,
        A.CypherValue,
        PE.match_pattern(shortest, db, env, params),
        rows => R.eval_ok{shortest_call_value(all, shortest_paths_of(PE.keep_shortest(shortest, rows)))}
      )
    case _ _:
      R.eval_error{R.runtime_unsupported_pattern{}}

# --- Patterns nested in expressions ------------------------------------------
# ExprEval cannot match patterns (PatternEval imports it), so an expression
# that holds a pattern is first rewritten here, in the row's environment:
# each pattern (tested, in EXISTS, or a pattern comprehension) becomes the
# literal it evaluates to. Inside a list comprehension, quantifier or reduce
# whose body holds a pattern, the list is walked here, element by element.

# Whether an expression, if there is one, holds a pattern or a subquery: a
# structural recursion on it.
def maybe_has_pattern(m: Maybe<&2, A.CypherExpr>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{e}:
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
        case A.expr_property{base, _}:
          maybe_has_pattern(Some{base})
        case A.expr_label_test{base, _}:
          maybe_has_pattern(Some{base})
        case A.expr_index{base, index}:
          Bool.or(maybe_has_pattern(Some{base}), maybe_has_pattern(Some{index}))
        case A.expr_slice{base, start, end, step}:
          Bool.or(maybe_has_pattern(Some{base}), Bool.or(maybe_has_pattern(start), Bool.or(maybe_has_pattern(end), maybe_has_pattern(step))))
        case A.expr_unary{_, arg}:
          maybe_has_pattern(Some{arg})
        case A.expr_binary{_, left, right}:
          Bool.or(maybe_has_pattern(Some{left}), maybe_has_pattern(Some{right}))
        case A.expr_function{name, arg <> rest, distinct}:
          Bool.or(maybe_has_pattern(Some{arg}), maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}))
        case A.expr_case{input, Nil{}, fallback}:
          Bool.or(maybe_has_pattern(input), maybe_has_pattern(fallback))
        case A.expr_case{input, A.cypher_case_branch{value, when, then} <> rest, fallback}:
          Bool.or(maybe_has_pattern(value), Bool.or(maybe_has_pattern(Some{when}), Bool.or(maybe_has_pattern(Some{then}), maybe_has_pattern(Some{A.expr_case{input, rest, fallback}}))))
        case A.expr_list{item <> rest}:
          Bool.or(maybe_has_pattern(Some{item}), maybe_has_pattern(Some{A.expr_list{rest}}))
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          Bool.or(maybe_has_pattern(Some{value}), maybe_has_pattern(Some{A.expr_map{rest}}))
        case A.expr_list_comprehension{_, list, where_expr, projection}:
          Bool.or(maybe_has_pattern(Some{list}), Bool.or(maybe_has_pattern(where_expr), maybe_has_pattern(Some{projection})))
        case A.expr_quantifier{_, _, list, where_expr}:
          Bool.or(maybe_has_pattern(Some{list}), maybe_has_pattern(Some{where_expr}))
        case A.expr_reduce{_, init, _, list, expression}:
          Bool.or(maybe_has_pattern(Some{init}), Bool.or(maybe_has_pattern(Some{list}), maybe_has_pattern(Some{expression})))
        case _:
          False{}

def has_pattern(e: A.CypherExpr) -> Bool:
  maybe_has_pattern(Some{e})

def first_expr(list: List<&2, A.CypherExpr>) -> A.CypherExpr:
  match list:
    case Nil{}:
      A.expr_literal{A.cypher_null{}}
    case x <> _:
      x

# --- Rebuilding an expression from rewritten children ---------------------------
# expr_replacing(e, new) is e with its children replaced by the new ones, in the
# order written (but a CASE's fallback comes before its branches). Each child has
# a place in new, one that may be missing (a slice's bound) too; None keeps
# what is there.

def first_new(new: List<&2, Maybe<&2, A.CypherExpr>>) -> Maybe<&2, A.CypherExpr>:
  match new:
    case Nil{}:
      None{}
    case x <> _:
      x

def rest_new(new: List<&2, Maybe<&2, A.CypherExpr>>) -> List<&2, Maybe<&2, A.CypherExpr>>:
  match new:
    case Nil{}:
      Nil{}
    case _ <> rest:
      rest

def replaced(new: Maybe<&2, A.CypherExpr>, old: A.CypherExpr) -> A.CypherExpr:
  match new:
    case None{}:
      old
    case Some{x}:
      x

def replaced_maybe(new: Maybe<&2, A.CypherExpr>, old: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match old:
    case None{}:
      new
    case Some{x}:
      Some{replaced(new, x)}

def items_replacing(
  items: List<&2, A.CypherExpr>,
  +new: List<&2, Maybe<&2, A.CypherExpr>>
) -> List<&2, A.CypherExpr>:
  match items:
    case Nil{}:
      Nil{}
    case item <> rest:
      replaced(first_new(new), item) <> items_replacing(rest, rest_new(new))

def entries_replacing(
  entries: List<&2, A.CypherMapEntryExpr>,
  +new: List<&2, Maybe<&2, A.CypherExpr>>
) -> List<&2, A.CypherMapEntryExpr>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry_expr{key, value} <> rest:
      A.cypher_map_entry_expr{key, replaced(first_new(new), value)} <> entries_replacing(rest, rest_new(new))

def branches_replacing(
  branches: List<&2, A.CypherCaseBranch>,
  new: List<&2, Maybe<&2, A.CypherExpr>>
) -> List<&2, A.CypherCaseBranch>:
  match branches new:
    case A.cypher_case_branch{input, when, then} <> rest new_input <> new_when <> new_then <> new_rest:
      A.cypher_case_branch{replaced_maybe(new_input, input), replaced(new_when, when), replaced(new_then, then)} <> branches_replacing(rest, new_rest)
    case _ _:
      branches

# rest1, rest2: new after its first one and two places
def expr_replacing_at(
  e: A.CypherExpr,
  +new: List<&2, Maybe<&2, A.CypherExpr>>,
  +rest1: List<&2, Maybe<&2, A.CypherExpr>>,
  +rest2: List<&2, Maybe<&2, A.CypherExpr>>
) -> A.CypherExpr:
  match e:
    case A.expr_property{base, name}:
      A.expr_property{replaced(first_new(new), base), name}
    case A.expr_label_test{base, label}:
      A.expr_label_test{replaced(first_new(new), base), label}
    case A.expr_index{base, index}:
      A.expr_index{replaced(first_new(new), base), replaced(first_new(rest1), index)}
    case A.expr_slice{base, start, end, step}:
      A.expr_slice{
        replaced(first_new(new), base),
        replaced_maybe(first_new(rest1), start),
        replaced_maybe(first_new(rest2), end),
        replaced_maybe(first_new(rest_new(rest2)), step),
      }
    case A.expr_unary{op, arg}:
      A.expr_unary{op, replaced(first_new(new), arg)}
    case A.expr_binary{op, left, right}:
      A.expr_binary{op, replaced(first_new(new), left), replaced(first_new(rest1), right)}
    case A.expr_function{name, args, distinct}:
      A.expr_function{name, items_replacing(args, new), distinct}
    case A.expr_case{input, branches, fallback}:
      A.expr_case{replaced_maybe(first_new(new), input), branches_replacing(branches, rest2), replaced_maybe(first_new(rest1), fallback)}
    case A.expr_list{items}:
      A.expr_list{items_replacing(items, new)}
    case A.expr_map{entries}:
      A.expr_map{entries_replacing(entries, new)}
    # the initial value and the list
    case A.expr_reduce{accumulator, init, variable, list, expression}:
      A.expr_reduce{accumulator, replaced(first_new(new), init), variable, replaced(first_new(rest1), list), expression}
    # its list
    case A.expr_list_comprehension{variable, list, where_expr, projection}:
      A.expr_list_comprehension{variable, replaced(first_new(new), list), where_expr, projection}
    case A.expr_quantifier{kind, variable, list, where_expr}:
      A.expr_quantifier{kind, variable, replaced(first_new(new), list), where_expr}
    case _:
      e

def expr_replacing(e: A.CypherExpr, +new: List<&2, Maybe<&2, A.CypherExpr>>) -> A.CypherExpr:
  expr_replacing_at(e, new, rest_new(new), rest_new(rest_new(new)))

# where an expression is rewritten: the database, the row and the parameters
type CypherSubstContext is Data:
  subst_context{db: R.CypherDatabase, env: List<&2, R.CypherBinding>, params: List<&2, R.CypherBinding>}

def subst_at(context: CypherSubstContext, env: List<&2, R.CypherBinding>) -> CypherSubstContext:
  match context:
    case subst_context{db, _, params}:
      subst_context{db, env, params}

def subst_item_rows_go(
  items: List<&2, A.CypherValue>,
  +variable: String,
  +env: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match items:
    case Nil{}:
      List.reverse(&2, List<&2, R.CypherBinding>, acc)
    case item <> rest:
      subst_item_rows_go(rest, variable, env, (R.cypher_binding{variable, item} <> env) <> acc)

# the rows a comprehension's list gives: each binds the variable to an element
def subst_item_rows(
  items: List<&2, A.CypherValue>,
  variable: String,
  context: CypherSubstContext
) -> List<&2, List<&2, R.CypherBinding>>:
  match context:
    case subst_context{_, env, _}:
      subst_item_rows_go(items, variable, env, Nil{})

# what subst_go does with the expression:
type CypherSubstMode is Data:
  # rewrite it, or the children it has left; done: the rewritten ones, newest
  # first (none for a fresh expression)
  subst_walk{done: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>}
  # its remaining elements or matches; last: the value the previous one gave
  # (none if its WHERE dropped it), acc: those before, newest first
  subst_loop{acc: List<&2, A.CypherValue>, last: R.CypherEval<Maybe<&2, A.CypherValue>>}

def subst_list_value(+value: A.CypherValue) -> R.CypherEval<List<&2, A.CypherValue>>:
  match value:
    case A.cypher_list{items}:
      R.eval_ok{items}
    case A.cypher_null{}:
      R.eval_ok{Nil{}}
    case _:
      R.eval_error{R.runtime_type_error{"list", R.value_type(value)}}

def subst_literal(result: R.CypherEval<A.CypherValue>) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{Some{A.expr_literal{value}}}

# a comprehension or a quantifier that holds no pattern is left as it is
def subst_when(holds: Bool, rewrite: Unit -> R.CypherEval<Maybe<&2, A.CypherExpr>>) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match holds:
    case True{}:
      rewrite(Unit{})
    case False{}:
      R.eval_ok{None{}}

# The whole expression with its children rewritten, or the first error (new:
# the results so far, newest first).
def subst_rebuilt(
  whole: Maybe<&2, A.CypherExpr>,
  done: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>,
  +new: List<&2, Maybe<&2, A.CypherExpr>>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match whole done:
    case None{} _:
      R.eval_ok{None{}}
    case Some{e} Nil{}:
      R.eval_ok{Some{expr_replacing(e, List.reverse(&2, Maybe<&2, A.CypherExpr>, new))}}
    case Some{_} R.eval_error{error} <> _:
      R.eval_error{error}
    case Some{e} R.eval_ok{child} <> rest:
      subst_rebuilt(Some{e}, rest, child <> new)

# the value of an expression (an absent WHERE is true) given its rewrite, None
# when it is left as it is
def subst_value(
  rewritten: R.CypherEval<Maybe<&2, A.CypherExpr>>,
  old: Maybe<&2, A.CypherExpr>,
  context: CypherSubstContext
) -> R.CypherEval<A.CypherValue>:
  match rewritten old context:
    case R.eval_error{error} _ _:
      R.eval_error{error}
    case R.eval_ok{Some{e}} _ subst_context{db, env, params}:
      E.eval(e, db, env, params)
    case R.eval_ok{None{}} Some{e} subst_context{db, env, params}:
      E.eval(e, db, env, params)
    case R.eval_ok{None{}} None{} _:
      R.eval_ok{A.cypher_bool{True{}}}

def subst_some(result: R.CypherEval<A.CypherValue>) -> R.CypherEval<Maybe<&2, A.CypherValue>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{Some{value}}

def subst_kept(kept: Bool, value: Unit -> R.CypherEval<A.CypherValue>) -> R.CypherEval<Maybe<&2, A.CypherValue>>:
  match kept:
    case True{}:
      subst_some(value(Unit{}))
    case False{}:
      R.eval_ok{None{}}

# an element's value if its WHERE is true
def subst_where(
  keep: R.CypherEval<A.CypherValue>,
  value: Unit -> R.CypherEval<A.CypherValue>
) -> R.CypherEval<Maybe<&2, A.CypherValue>>:
  match keep:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{kept}:
      subst_kept(R.value_is_true(kept), value)

def subst_push(value: Maybe<&2, A.CypherValue>, acc: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match value:
    case None{}:
      acc
    case Some{kept}:
      kept <> acc

# the literal list of a loop's values once its last one is done
def subst_loop_done(
  last: R.CypherEval<Maybe<&2, A.CypherValue>>,
  acc: List<&2, A.CypherValue>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match last:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{Some{A.expr_literal{A.cypher_list{List.reverse(&2, A.CypherValue, subst_push(value, acc))}}}}

# kind(x IN list WHERE p) from p's value for each element: the quantifier over
# those values (kind(x IN [p1, p2, ...] WHERE x))
def subst_quantifier(
  kind: A.CypherQuantifierKind,
  +variable: String,
  values: R.CypherEval<Maybe<&2, A.CypherExpr>>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match values:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{list}:
      R.eval_ok{Some{A.expr_quantifier{kind, variable, first_expr(A.maybe_list(list)), A.expr_variable{variable}}}}

# the rows a comprehension or a quantifier walks, from its list's rewritten expression
def subst_list(
  rewritten: R.CypherEval<Maybe<&2, A.CypherExpr>>,
  list: A.CypherExpr,
  +variable: String,
  +context: CypherSubstContext
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  R.eval_bind(
    A.CypherValue,
    List<&2, List<&2, R.CypherBinding>>,
    subst_value(rewritten, Some{list}, context),
    +value => R.eval_bind(List<&2, A.CypherValue>, List<&2, List<&2, R.CypherBinding>>, subst_list_value(value), items => R.eval_ok{subst_item_rows(items, variable, context)})
  )

# a reduce's row: its accumulator bound to the value so far
def subst_accumulated(name: String, value: Maybe<&2, A.CypherValue>, env: List<&2, R.CypherBinding>) -> List<&2, R.CypherBinding>:
  match value:
    case None{}:
      env
    case Some{bound}:
      R.cypher_binding{name, bound} <> env

# a reduce's value: the one its last element gave
def subst_last(last: R.CypherEval<Maybe<&2, A.CypherValue>>) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match last:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{None{}}
    case R.eval_ok{Some{value}}:
      R.eval_ok{Some{A.expr_literal{value}}}

# a reduce of a null list is null
def subst_reduce_over(
  list: A.CypherValue,
  variable: String,
  context: CypherSubstContext,
  loop: List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<Maybe<&2, A.CypherExpr>>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match list:
    case A.cypher_null{}:
      R.eval_ok{Some{A.expr_literal{A.cypher_null{}}}}
    case +value:
      R.eval_bind(List<&2, A.CypherValue>, Maybe<&2, A.CypherExpr>, subst_list_value(value), items => loop(subst_item_rows(items, variable, context)))

# a reduce whose expression holds a pattern walks its list by the loop, from
# its initial value
def subst_reduce(
  walked: Bool,
  whole: Maybe<&2, A.CypherExpr>,
  init: A.CypherExpr,
  new_init: R.CypherEval<Maybe<&2, A.CypherExpr>>,
  list: A.CypherExpr,
  new_list: R.CypherEval<Maybe<&2, A.CypherExpr>>,
  variable: String,
  +context: CypherSubstContext,
  loop: A.CypherValue -> List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<Maybe<&2, A.CypherExpr>>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match walked:
    case False{}:
      subst_rebuilt(whole, [new_init, new_list], Nil{})
    case True{}:
      R.eval_bind(
        A.CypherValue,
        Maybe<&2, A.CypherExpr>,
        subst_value(new_init, Some{init}, context),
        value => R.eval_bind(A.CypherValue, Maybe<&2, A.CypherExpr>, subst_value(new_list, Some{list}, context), over => subst_reduce_over(over, variable, context, loop(value)))
      )

# shortestPath(pattern) / allShortestPaths(pattern): its value; another call
# goes on
def subst_shortest(
  kind: Maybe<&2, Bool>,
  args: List<&2, A.CypherExpr>,
  context: CypherSubstContext,
  other: Unit -> R.CypherEval<Maybe<&2, A.CypherExpr>>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match kind context:
    case Some{all} subst_context{db, env, params}:
      subst_literal(eval_shortest_call(Some{all}, args, db, env, params))
    case None{} _:
      other(Unit{})

# the value of a pattern or of EXISTS { pattern }
def subst_pattern_value(e: A.CypherExpr, context: CypherSubstContext) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match context:
    case subst_context{db, env, params}:
      subst_literal(eval_pattern_expression(e, db, env, params))

# the value of EXISTS { } or COUNT { }, run by the hook
def subst_subquery(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  request: CypherSubquery,
  +counted: Bool,
  context: CypherSubstContext
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match context:
    case subst_context{db, env, params}:
      R.eval_bind(
        CypherSubqueryResult,
        Maybe<&2, A.CypherExpr>,
        hook(db, params, request, env),
        +result => R.eval_ok{Some{A.expr_literal{Bool.pick(A.CypherValue, counted, subquery_count_value(result), subquery_exists_value(result))}}}
      )

# a pattern comprehension whose WHERE or projection holds a pattern walks its
# matches by the loop
def subst_pattern_comprehension(
  walked: Bool,
  +pattern: A.CypherPattern,
  where_expr: Maybe<&2, A.CypherExpr>,
  projection: A.CypherExpr,
  context: CypherSubstContext,
  loop: List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<Maybe<&2, A.CypherExpr>>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match walked context:
    case True{} subst_context{db, env, params}:
      R.eval_bind(List<&2, List<&2, R.CypherBinding>>, Maybe<&2, A.CypherExpr>, PE.match_pattern(pattern, db, env, params), loop)
    case False{} subst_context{db, env, params}:
      subst_literal(eval_pattern_comprehension(pattern, where_expr, projection, db, env, params))

# An expression with its patterns replaced by the literals they evaluate to, or
# None when it is left as it is (a leaf, or no expression): a structural
# recursion read left to right (m, turn, rows), as ExprEval.eval_go. A child is
# rewritten by a call on it, as its own whole expression (m shrinks); a list of
# children is walked by calls on the same constructor holding fewer of them,
# whole staying the whole expression (m shrinks); a loop over a list's elements
# or a pattern's matches, as rows, is a tail call with the rest of them (rows
# shrinks), entered by a call with turn 0n (turn shrinks from 1n). Children are
# all rewritten before subst_rebuilt picks the first error, if any; where the
# value of one decides whether another is needed (a WHERE, a loop's list), it
# comes first. (Kept small: there is a copy for every hook.)
def subst_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  m: Maybe<&2, A.CypherExpr>,
  +turn: Nat,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +whole: Maybe<&2, A.CypherExpr>,
  mode: CypherSubstMode,
  +context: CypherSubstContext
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match m turn rows mode:
    # lists of children: a list, a call, a map, a CASE
    case Some{A.expr_list{+item <> rest}} _ _ subst_walk{done}:
      subst_go(~hook, Some{A.expr_list{rest}}, turn, Nil{}, whole, subst_walk{subst_go(~hook, Some{item}, 1n, Nil{}, Some{item}, subst_walk{Nil{}}, context) <> done}, context)
    # (a call is walked with turn 0n, once it is known not to be a shortestPath)
    case Some{A.expr_function{+name, +args, +distinct}} 1n+left _ subst_walk{_}:
      subst_shortest(
        shortest_call_kind(name, args),
        args,
        context,
        _ => subst_go(~hook, Some{A.expr_function{name, args, distinct}}, left, Nil{}, whole, subst_walk{Nil{}}, context)
      )
    case Some{A.expr_function{name, +arg <> rest, distinct}} _ _ subst_walk{done}:
      subst_go(~hook, Some{A.expr_function{name, rest, distinct}}, turn, Nil{}, whole, subst_walk{subst_go(~hook, Some{arg}, 1n, Nil{}, Some{arg}, subst_walk{Nil{}}, context) <> done}, context)
    case Some{A.expr_map{A.cypher_map_entry_expr{_, +entry_value} <> rest}} _ _ subst_walk{done}:
      subst_go(~hook, Some{A.expr_map{rest}}, turn, Nil{}, whole, subst_walk{subst_go(~hook, Some{entry_value}, 1n, Nil{}, Some{entry_value}, subst_walk{Nil{}}, context) <> done}, context)
    # (a CASE's input and fallback are the first two, once its branches are done)
    case Some{A.expr_case{input, A.cypher_case_branch{+value, +when, +then} <> rest, fallback}} _ _ subst_walk{done}:
      subst_go(~hook, Some{A.expr_case{input, rest, fallback}}, turn, Nil{}, whole, subst_walk{subst_go(~hook, Some{then}, 1n, Nil{}, Some{then}, subst_walk{Nil{}}, context) <> subst_go(~hook, Some{when}, 1n, Nil{}, Some{when}, subst_walk{Nil{}}, context) <> subst_go(~hook, value, 1n, Nil{}, value, subst_walk{Nil{}}, context) <> done}, context)
    case Some{A.expr_case{+input, Nil{}, +fallback}} _ _ subst_walk{done}:
      subst_rebuilt(whole, subst_go(~hook, input, 1n, Nil{}, input, subst_walk{Nil{}}, context) <> subst_go(~hook, fallback, 1n, Nil{}, fallback, subst_walk{Nil{}}, context) <> List.reverse(&2, R.CypherEval<Maybe<&2, A.CypherExpr>>, done), Nil{})

    # a comprehension's, a quantifier's and a reduce's elements, a pattern
    # comprehension's matches
    case Some{A.expr_list_comprehension{variable, list, +where_expr, +projection}} _ row <> rest subst_loop{acc, R.eval_ok{value}}:
      +at = subst_at(context, row)
      subst_go(~hook, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, turn, rest, whole, subst_loop{subst_push(value, acc), subst_where(subst_value(subst_go(~hook, where_expr, 1n, Nil{}, where_expr, subst_walk{Nil{}}, at), where_expr, at), _ => subst_value(subst_go(~hook, Some{projection}, 1n, Nil{}, Some{projection}, subst_walk{Nil{}}, at), Some{projection}, at))}, context)
    case Some{A.expr_quantifier{kind, variable, list, +where_expr}} _ row <> rest subst_loop{acc, R.eval_ok{value}}:
      +at = subst_at(context, row)
      subst_go(~hook, Some{A.expr_quantifier{kind, variable, list, where_expr}}, turn, rest, whole, subst_loop{subst_push(value, acc), subst_some(subst_value(subst_go(~hook, Some{where_expr}, 1n, Nil{}, Some{where_expr}, subst_walk{Nil{}}, at), Some{where_expr}, at))}, context)
    case Some{A.expr_pattern_comprehension{variable, pattern, +where_expr, +projection}} _ row <> rest subst_loop{acc, R.eval_ok{value}}:
      +at = subst_at(context, row)
      subst_go(~hook, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, turn, rest, whole, subst_loop{subst_push(value, acc), subst_where(subst_value(subst_go(~hook, where_expr, 1n, Nil{}, where_expr, subst_walk{Nil{}}, at), where_expr, at), _ => subst_value(subst_go(~hook, Some{projection}, 1n, Nil{}, Some{projection}, subst_walk{Nil{}}, at), Some{projection}, at))}, context)
    case Some{A.expr_quantifier{kind, variable, _, _}} _ _ subst_loop{acc, last}:
      subst_quantifier(kind, variable, subst_loop_done(last, acc))
    case Some{A.expr_list_comprehension{_, _, _, _}} _ _ subst_loop{acc, last}:
      subst_loop_done(last, acc)
    case Some{A.expr_pattern_comprehension{_, _, _, _}} _ _ subst_loop{acc, last}:
      subst_loop_done(last, acc)
    case Some{A.expr_reduce{+accumulator, init, variable, list, +expression}} _ row <> rest subst_loop{acc, R.eval_ok{value}}:
      +at = subst_at(context, subst_accumulated(accumulator, value, row))
      subst_go(~hook, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, turn, rest, whole, subst_loop{acc, subst_some(subst_value(subst_go(~hook, Some{expression}, 1n, Nil{}, Some{expression}, subst_walk{Nil{}}, at), Some{expression}, at))}, context)
    case Some{A.expr_reduce{_, _, _, _, _}} _ _ subst_loop{_, last}:
      subst_last(last)

    # entering a loop
    case Some{A.expr_reduce{accumulator, +init, +variable, +list, +expression}} 1n+left _ subst_walk{_}:
      subst_reduce(
        has_pattern(expression),
        whole,
        init,
        subst_go(~hook, Some{init}, 1n, Nil{}, Some{init}, subst_walk{Nil{}}, context),
        list,
        subst_go(~hook, Some{list}, 1n, Nil{}, Some{list}, subst_walk{Nil{}}, context),
        variable,
        context,
        value => item_rows => subst_go(~hook, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, left, item_rows, whole, subst_loop{Nil{}, R.eval_ok{Some{value}}}, context)
      )
    case Some{A.expr_pattern_comprehension{variable, +pattern, +where_expr, +projection}} 1n+left _ subst_walk{_}:
      subst_pattern_comprehension(
        Bool.or(maybe_has_pattern(where_expr), has_pattern(projection)),
        pattern,
        where_expr,
        projection,
        context,
        matches => subst_go(~hook, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, left, matches, whole, subst_loop{Nil{}, R.eval_ok{None{}}}, context)
      )
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n+left _ subst_walk{_}:
      subst_when(
        Bool.or(has_pattern(list), Bool.or(maybe_has_pattern(where_expr), has_pattern(projection))),
        _ => R.eval_bind(
          List<&2, List<&2, R.CypherBinding>>,
          Maybe<&2, A.CypherExpr>,
          subst_list(subst_go(~hook, Some{list}, 1n, Nil{}, Some{list}, subst_walk{Nil{}}, context), list, variable, context),
          item_rows => subst_go(~hook, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, left, item_rows, whole, subst_loop{Nil{}, R.eval_ok{None{}}}, context)
        )
      )
    case Some{A.expr_quantifier{kind, +variable, +list, +where_expr}} 1n+left _ subst_walk{_}:
      subst_when(
        Bool.or(has_pattern(list), has_pattern(where_expr)),
        _ => R.eval_bind(
          List<&2, List<&2, R.CypherBinding>>,
          Maybe<&2, A.CypherExpr>,
          subst_list(subst_go(~hook, Some{list}, 1n, Nil{}, Some{list}, subst_walk{Nil{}}, context), list, variable, context),
          item_rows => subst_go(~hook, Some{A.expr_quantifier{kind, variable, list, where_expr}}, left, item_rows, whole, subst_loop{Nil{}, R.eval_ok{None{}}}, context)
        )
      )

    # patterns and subqueries: their values
    case Some{A.expr_pattern{pattern}} _ _ subst_walk{_}:
      subst_pattern_value(A.expr_pattern{pattern}, context)
    case Some{A.expr_exists{pattern}} _ _ subst_walk{_}:
      subst_pattern_value(A.expr_exists{pattern}, context)
    case Some{A.expr_exists_subquery{tokens}} _ _ subst_walk{_}:
      subst_subquery(~hook, subquery_exists{tokens}, False{}, context)
    case Some{A.expr_count_subquery{tokens}} _ _ subst_walk{_}:
      subst_subquery(~hook, subquery_count{tokens}, True{}, context)

    # a fixed number of children
    case Some{A.expr_unary{_, +arg}} _ _ subst_walk{_}:
      subst_rebuilt(whole, [subst_go(~hook, Some{arg}, 1n, Nil{}, Some{arg}, subst_walk{Nil{}}, context)], Nil{})
    case Some{A.expr_binary{_, +left, +right}} _ _ subst_walk{_}:
      subst_rebuilt(whole, [subst_go(~hook, Some{left}, 1n, Nil{}, Some{left}, subst_walk{Nil{}}, context), subst_go(~hook, Some{right}, 1n, Nil{}, Some{right}, subst_walk{Nil{}}, context)], Nil{})
    case Some{A.expr_property{+base, _}} _ _ subst_walk{_}:
      subst_rebuilt(whole, [subst_go(~hook, Some{base}, 1n, Nil{}, Some{base}, subst_walk{Nil{}}, context)], Nil{})
    case Some{A.expr_label_test{+base, _}} _ _ subst_walk{_}:
      subst_rebuilt(whole, [subst_go(~hook, Some{base}, 1n, Nil{}, Some{base}, subst_walk{Nil{}}, context)], Nil{})
    case Some{A.expr_index{+base, +index}} _ _ subst_walk{_}:
      subst_rebuilt(whole, [subst_go(~hook, Some{base}, 1n, Nil{}, Some{base}, subst_walk{Nil{}}, context), subst_go(~hook, Some{index}, 1n, Nil{}, Some{index}, subst_walk{Nil{}}, context)], Nil{})
    case Some{A.expr_slice{+base, +start, +end, +step}} _ _ subst_walk{_}:
      subst_rebuilt(whole, [subst_go(~hook, Some{base}, 1n, Nil{}, Some{base}, subst_walk{Nil{}}, context), subst_go(~hook, start, 1n, Nil{}, start, subst_walk{Nil{}}, context), subst_go(~hook, end, 1n, Nil{}, end, subst_walk{Nil{}}, context), subst_go(~hook, step, 1n, Nil{}, step, subst_walk{Nil{}}, context)], Nil{})

    # the end of a list of children, or left as it is
    case _ _ _ subst_walk{done}:
      subst_rebuilt(whole, List.reverse(&2, R.CypherEval<Maybe<&2, A.CypherExpr>>, done), Nil{})
    case _ _ _ _:
      R.eval_ok{None{}}

# expressions with their patterns replaced, in order (acc: newest first)
def subst_all(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  es: List<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherExpr>
) -> R.CypherEval<List<&2, A.CypherExpr>>:
  match es:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherExpr, acc)}
    case +e <> rest:
      R.eval_bind(
        Maybe<&2, A.CypherExpr>,
        List<&2, A.CypherExpr>,
        subst_when(has_pattern(e), _ => subst_go(~hook, Some{e}, 1n, Nil{}, Some{e}, subst_walk{Nil{}}, subst_context{db, env, params})),
        done => subst_all(~hook, rest, db, env, params, replaced(done, e) <> acc)
      )

# the value of an expression, its patterns replaced first when it holds some
def eval_expression_with(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  +expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  +context : CypherSubstContext = subst_context{db, env, params}
  subst_value(subst_when(has_pattern(expr), _ => subst_go(~hook, Some{expr}, 1n, Nil{}, Some{expr}, subst_walk{Nil{}}, context)), Some{expr}, context)

# where no query runner is at hand (a projection), EXISTS { ... } is unsupported
def no_subquery_hook(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<CypherSubqueryResult>:
  R.eval_error{R.runtime_unsupported_pattern{}}

def eval_expression(
  +expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  eval_expression_with(~no_subquery_hook, expr, db, env, params)
