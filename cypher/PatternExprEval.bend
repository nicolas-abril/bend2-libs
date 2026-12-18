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

# --- What an expression asks (ExprEval.CypherAsk) -------------------------------
# A pattern's matches are PatternEval's; a subquery's rows are the hook's. The
# paths of shortestPath(pattern) are the matches of the pattern's first part as
# a shortestPath part bound to a hidden name, kept when shortest.

def shortest_call_pattern(+all: Bool, chain: Maybe<&2, A.CypherPatternChain>) -> A.CypherPattern:
  match chain:
    case None{}:
      A.cypher_pattern{Nil{}}
    case Some{value}:
      A.cypher_pattern{[A.pattern_part_shortest{Some{PE.shortest_path_name()}, all, value}]}

def match_path(path: Maybe<&2, A.CypherValue>, rest: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match path:
    case None{}:
      rest
    case Some{value}:
      [R.cypher_binding{PE.shortest_path_name(), value}] <> rest

def hook_rows(result: R.CypherEval<CypherSubqueryResult>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{subquery_result_rows(value)}

# a row a path, binding only it
def shortest_rows(rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> rest:
      match_path(R.env_get(PE.shortest_path_name(), row), shortest_rows(rest))

# --- Patterns in a pattern's conditions --------------------------------------------
# A property map value or an inline WHERE that holds a pattern is tested as a
# MATCH clause tests it (QueryEval): PatternEval.lift_conditions moves it out of
# the pattern, and the rows of the rest of the pattern are kept where it is
# true. It is evaluated by the evaluator of expressions, whose patterns are
# answered by inner: patterns nested three deep in conditions are answered so;
# deeper ones are unsupported.

# (acc: newest first)
def filter_rows(
  ~inner: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  +cond: A.CypherExpr,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
    case +env <> rest:
      R.eval_bind(
        A.CypherValue,
        List<&2, List<&2, R.CypherBinding>>,
        E.eval_with(~inner, cond, db, env, params),
        value => filter_rows(~inner, cond, rest, db, params, Bool.pick(List<&2, List<&2, R.CypherBinding>>, R.value_is_true(value), env <> acc, acc))
      )

def kept_rows(~inner: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, cond: Maybe<&2, A.CypherExpr>, +rows: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, +db: R.CypherDatabase, +params: List<&2, R.CypherBinding>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match cond:
    case None{}:
      rows
    case Some{c}:
      R.eval_bind(List<&2, List<&2, R.CypherBinding>>, List<&2, List<&2, R.CypherBinding>>, rows, found => filter_rows(~inner, c, found, db, params, Nil{}))

# the matches of a pattern, its conditions that hold patterns tested by inner
def lifted_rows(~inner: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, +l: PE.CypherLifted, +db: R.CypherDatabase, +env: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  kept_rows(~inner, PE.lifted_condition(l), PE.match_pattern(PE.lifted_pattern(l), db, env, params), db, params)

def pattern_rows(~inner: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, +pattern: A.CypherPattern, +db: R.CypherDatabase, +env: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  +l = PE.lift_conditions(pattern)
  R.eval_bind(List<&2, List<&2, R.CypherBinding>>, List<&2, List<&2, R.CypherBinding>>, lifted_rows(~inner, l, db, env, params), rows => R.eval_ok{PE.drop_hidden_names(PE.lifted_pattern(l), rows)})

def shortest_rows_of(~inner: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, +all: Bool, +pattern: A.CypherPattern, +db: R.CypherDatabase, +env: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  +l = PE.lift_conditions(shortest_call_pattern(all, first_chain(pattern)))
  R.eval_bind(List<&2, List<&2, R.CypherBinding>>, List<&2, List<&2, R.CypherBinding>>, lifted_rows(~inner, l, db, env, params), rows => R.eval_ok{shortest_rows(PE.keep_shortest(PE.lifted_pattern(l), rows))})

# answers with patterns n levels deep in conditions, no subquery
def ask_deep0(+db: R.CypherDatabase, +params: List<&2, R.CypherBinding>, ask: E.CypherAsk, +env: List<&2, R.CypherBinding>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match ask:
    case E.ask_pattern{pattern}:
      PE.match_pattern(pattern, db, env, params)
    case E.ask_shortest{+all, pattern}:
      +shortest = shortest_call_pattern(all, first_chain(pattern))
      R.eval_bind(List<&2, List<&2, R.CypherBinding>>, List<&2, List<&2, R.CypherBinding>>, PE.match_pattern(shortest, db, env, params), rows => R.eval_ok{shortest_rows(PE.keep_shortest(shortest, rows))})
    case _:
      R.eval_error{R.runtime_unsupported_pattern{}}

def ask_deep1(+db: R.CypherDatabase, +params: List<&2, R.CypherBinding>, ask: E.CypherAsk, +env: List<&2, R.CypherBinding>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match ask:
    case E.ask_pattern{pattern}:
      pattern_rows(~(+d => +pp => a => +r => ask_deep0(d, pp, a, r)), pattern, db, env, params)
    case E.ask_shortest{all, pattern}:
      shortest_rows_of(~(+d => +pp => a => +r => ask_deep0(d, pp, a, r)), all, pattern, db, env, params)
    case _:
      R.eval_error{R.runtime_unsupported_pattern{}}

def ask_deep2(+db: R.CypherDatabase, +params: List<&2, R.CypherBinding>, ask: E.CypherAsk, +env: List<&2, R.CypherBinding>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match ask:
    case E.ask_pattern{pattern}:
      pattern_rows(~(+d => +pp => a => +r => ask_deep1(d, pp, a, r)), pattern, db, env, params)
    case E.ask_shortest{all, pattern}:
      shortest_rows_of(~(+d => +pp => a => +r => ask_deep1(d, pp, a, r)), all, pattern, db, env, params)
    case _:
      R.eval_error{R.runtime_unsupported_pattern{}}

# (run: the hook's answer to a subquery, here)
def ask_rows(
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  ask: E.CypherAsk,
  +env: List<&2, R.CypherBinding>,
  run: CypherSubquery -> R.CypherEval<CypherSubqueryResult>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match ask:
    case E.ask_pattern{pattern}:
      pattern_rows(~(+d => +pp => a => +r => ask_deep2(d, pp, a, r)), pattern, db, env, params)
    case E.ask_shortest{all, pattern}:
      shortest_rows_of(~(+d => +pp => a => +r => ask_deep2(d, pp, a, r)), all, pattern, db, env, params)
    case E.ask_exists{tokens}:
      hook_rows(run(subquery_exists{tokens}))
    case E.ask_count{tokens}:
      hook_rows(run(subquery_count{tokens}))

# --- Expressions that hold patterns --------------------------------------------

# Whether an expression, if there is one, holds a pattern or a subquery.
def maybe_has_pattern(m: Maybe<&2, A.CypherExpr>) -> Bool:
  PE.maybe_has_pattern(m)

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

def subst_literal(result: R.CypherEval<A.CypherValue>) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{Some{A.expr_literal{value}}}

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

# the value of an expression, its patterns and subqueries included
def eval_expression_with(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  expr: A.CypherExpr,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  E.eval_with(~(+d => +p => a => +r => ask_rows(d, p, a, r, q => hook(d, p, q, r))), expr, db, env, params)

# An update reads its expressions by ExprEval.eval, which knows no patterns: one
# that holds a pattern becomes the literal it evaluates to first.
def subst_one(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<CypherSubqueryResult>,
  holds: Bool,
  expr: A.CypherExpr,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherExpr>:
  match holds:
    case False{}:
      R.eval_ok{expr}
    case True{}:
      R.eval_bind(A.CypherValue, A.CypherExpr, eval_expression_with(~hook, expr, db, env, params), value => R.eval_ok{A.expr_literal{value}})

# (acc: newest first)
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
        A.CypherExpr,
        List<&2, A.CypherExpr>,
        subst_one(~hook, has_pattern(e), e, db, env, params),
        done => subst_all(~hook, rest, db, env, params, done <> acc)
      )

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
