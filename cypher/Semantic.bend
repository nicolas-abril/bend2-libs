import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./StaticTypes.bend as ST
import ./ExprEval.bend as E
import ./Integer.bend as I
import ./ProjectionEval.bend as PRJ
import ./ProcedureEval.bend as PE
import ./Parser.bend as P
import ./QueryParser.bend as QP
import ./Tokens.bend as T

# Compile-time semantic analysis of a parsed query, run before evaluation.
#
# The pass walks the clauses in order with a scope of variables and their
# static types (node, relationship, relationship list, path, or a value type
# known from literals and aliases), and rejects what openCypher rejects at
# compile time: undefined variables, variables rebound with another kind,
# misplaced aggregations, operands of a statically wrong type, invalid
# projections (aliases, column names, ORDER BY over aggregations), invalid
# CREATE / MERGE patterns and invalid procedure calls. Errors are
# `R.runtime_semantic_error{category, detail}`: the category is the error
# class the TCK expects (SyntaxError, TypeError, ParameterMissing, ...), the
# detail the TCK's error detail (VariableTypeConflict, UndefinedVariable, ...).
#
# Unknown types are `ST.st_any`: a check rejects only what is certainly wrong.

# --- Static types ------------------------------------------------------------

type SPair is Data:
  spair{key: String, col: String}

type SBind is Data:
  sb_node{name: String, decorated: Bool, single: Bool}
  sb_rel{name: String, varlen: Bool}
  sb_path{name: String}

type SMode is Data:
  smode_match{}
  smode_create{}

def serr(+detail: String) -> R.CypherRuntimeError:
  R.runtime_semantic_error{"SyntaxError", detail}

def terr(+detail: String) -> R.CypherRuntimeError:
  R.runtime_semantic_error{"TypeError", detail}

# --- Scope -------------------------------------------------------------------

def scope_has(+name: String, scope: List<&2, ST.SVar>) -> Bool:
  match scope:
    case Nil{}:
      False{}
    case ST.svar{key, _} <> rest:
      Bool.or(String.eq(key, name), scope_has(name, rest))

def scope_names(scope: List<&2, ST.SVar>) -> List<&2, String>:
  match scope:
    case Nil{}:
      Nil{}
    case ST.svar{key, _} <> rest:
      key <> scope_names(rest)

def scope_without(+names: List<&2, String>, scope: List<&2, ST.SVar>) -> List<&2, ST.SVar>:
  match scope:
    case Nil{}:
      Nil{}
    case ST.svar{+key, ty} <> +rest:
      List.append(
        &2,
        ST.SVar,
        Bool.pick(List<&2, ST.SVar>, List.contains(~String, ~String.eq, names, key), Nil{}, [ST.svar{key, ty}]),
        scope_without(names, rest)
      )

def names_have_duplicate(+names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case +name <> +rest:
      Bool.or(List.contains(~String, ~String.eq, rest, name), names_have_duplicate(rest))

def pair_get(+key: String, pairs: List<&2, SPair>) -> Maybe<&2, String>:
  match pairs:
    case Nil{}:
      None{}
    case spair{name, +col} <> rest:
      Bool.pick(Maybe<&2, String>, String.eq(name, key), Some{col}, pair_get(key, rest))

def maybe_is_some(+value: Maybe<&2, A.CypherExpr>) -> Bool:
  match value:
    case None{}:
      False{}
    case Some{_}:
      True{}

def list_is_empty(+items: List<&2, A.CypherExpr>) -> Bool:
  match items:
    case Nil{}:
      True{}
    case _:
      False{}

# --- Patterns ----------------------------------------------------------------

def range_is_variable(+range: A.CypherRange) -> Bool:
  match range:
    case A.range_none{}:
      False{}
    case _:
      True{}

def node_exprs(+node: A.CypherNodePattern) -> List<&2, A.CypherExpr>:
  match node:
    case A.cypher_node_pattern{_, _, properties, predicate}:
      List.append(&2, A.CypherExpr, A.maybe_list(properties), A.maybe_list(predicate))

def rel_exprs(+rel: A.CypherRelationshipPattern) -> List<&2, A.CypherExpr>:
  match rel:
    case A.cypher_relationship_pattern{_, _, _, _, properties, predicate}:
      List.append(&2, A.CypherExpr, A.maybe_list(properties), A.maybe_list(predicate))

def segments_exprs(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, A.CypherExpr>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{rel, node} <> rest:
      List.append(&2, A.CypherExpr, List.append(&2, A.CypherExpr, rel_exprs(rel), node_exprs(node)), segments_exprs(rest))

def chain_exprs(+chain: A.CypherPatternChain) -> List<&2, A.CypherExpr>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      List.append(&2, A.CypherExpr, node_exprs(start), segments_exprs(segments))

def parts_exprs(parts: List<&2, A.CypherPatternPart>) -> List<&2, A.CypherExpr>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      List.append(&2, A.CypherExpr, chain_exprs(chain), parts_exprs(rest))
    case A.pattern_part_named{_, chain} <> rest:
      List.append(&2, A.CypherExpr, chain_exprs(chain), parts_exprs(rest))
    case A.pattern_part_shortest{_, _, chain} <> rest:
      List.append(&2, A.CypherExpr, chain_exprs(chain), parts_exprs(rest))

def pattern_exprs(+pattern: A.CypherPattern) -> List<&2, A.CypherExpr>:
  match pattern:
    case A.cypher_pattern{parts}:
      parts_exprs(parts)

def node_is_decorated(+labels: List<&2, String>, +properties: Maybe<&2, A.CypherExpr>) -> Bool:
  match labels:
    case Nil{}:
      maybe_is_some(properties)
    case _:
      True{}

def node_binds(+node: A.CypherNodePattern, +single: Bool) -> List<&2, SBind>:
  match node:
    case A.cypher_node_pattern{Some{name}, labels, properties, _}:
      [sb_node{name, node_is_decorated(labels, properties), single}]
    case _:
      Nil{}

def rel_binds(+rel: A.CypherRelationshipPattern) -> List<&2, SBind>:
  match rel:
    case A.cypher_relationship_pattern{_, Some{name}, _, range, _, _}:
      [sb_rel{name, range_is_variable(range)}]
    case _:
      Nil{}

def segments_binds(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, SBind>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{rel, node} <> rest:
      List.append(&2, SBind, List.append(&2, SBind, rel_binds(rel), node_binds(node, False{})), segments_binds(rest))

def segments_are_empty(+segments: List<&2, A.CypherRelationshipSegment>) -> Bool:
  match segments:
    case Nil{}:
      True{}
    case _:
      False{}

def chain_binds(+chain: A.CypherPatternChain) -> List<&2, SBind>:
  match chain:
    case A.cypher_pattern_chain{start, +segments}:
      List.append(&2, SBind, node_binds(start, segments_are_empty(segments)), segments_binds(segments))

def parts_binds(parts: List<&2, A.CypherPatternPart>) -> List<&2, SBind>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      List.append(&2, SBind, chain_binds(chain), parts_binds(rest))
    case A.pattern_part_named{name, chain} <> rest:
      List.append(&2, SBind, List.append(&2, SBind, chain_binds(chain), [sb_path{name}]), parts_binds(rest))
    case A.pattern_part_shortest{None{}, _, chain} <> rest:
      List.append(&2, SBind, chain_binds(chain), parts_binds(rest))
    case A.pattern_part_shortest{Some{name}, _, chain} <> rest:
      List.append(&2, SBind, List.append(&2, SBind, chain_binds(chain), [sb_path{name}]), parts_binds(rest))

def pattern_binds(+pattern: A.CypherPattern) -> List<&2, SBind>:
  match pattern:
    case A.cypher_pattern{parts}:
      parts_binds(parts)

def segments_rels(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, A.CypherRelationshipPattern>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{rel, _} <> rest:
      rel <> segments_rels(rest)

def parts_rels(parts: List<&2, A.CypherPatternPart>) -> List<&2, A.CypherRelationshipPattern>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{_, segments}} <> rest:
      List.append(&2, A.CypherRelationshipPattern, segments_rels(segments), parts_rels(rest))
    case A.pattern_part_named{_, A.cypher_pattern_chain{_, segments}} <> rest:
      List.append(&2, A.CypherRelationshipPattern, segments_rels(segments), parts_rels(rest))
    case A.pattern_part_shortest{_, _, A.cypher_pattern_chain{_, segments}} <> rest:
      List.append(&2, A.CypherRelationshipPattern, segments_rels(segments), parts_rels(rest))

def pattern_rels(+pattern: A.CypherPattern) -> List<&2, A.CypherRelationshipPattern>:
  match pattern:
    case A.cypher_pattern{parts}:
      parts_rels(parts)

def kinds_single(+kinds: List<&2, String>) -> Bool:
  match kinds:
    case [_]:
      True{}
    case _:
      False{}

def direction_directed(+direction: A.CypherDirection) -> Bool:
  match direction:
    case A.direction_left{}: True{}
    case A.direction_right{}: True{}
    case _: False{}

# CREATE (directed = True) and MERGE (directed = False) relationship rules.
def check_update_rels(+directed: Bool, rels: List<&2, A.CypherRelationshipPattern>) -> R.CypherEval<Bool>:
  match rels:
    case Nil{}:
      R.eval_ok{True{}}
    case A.cypher_relationship_pattern{direction, _, kinds, range, _, _} <> rest:
      Bool.pick(
        R.CypherEval<Bool>,
        kinds_single(kinds),
        Bool.pick(
          R.CypherEval<Bool>,
          Bool.and(directed, Bool.not(direction_directed(direction))),
          R.eval_error{serr("RequiresDirectedRelationship")},
          Bool.pick(
            R.CypherEval<Bool>,
            range_is_variable(range),
            R.eval_error{serr("CreatingVarLength")},
            check_update_rels(directed, rest)
          )
        ),
        R.eval_error{serr("NoSingleRelationshipType")}
      )

# --- Expressions: structure ----------------------------------------------------

# Whether an expression has an aggregate call, as a structural recursion on
# it (found: an earlier part had one). An optional part is passed as it is
# (None has none). A list of parts (a function's arguments, a list's items, a
# map's values, CASE branches) is walked with the same expression rebuilt with
# the rest.
def agg_in(m: Maybe<&2, A.CypherExpr>, found: Bool) -> Bool:
  match m:
    case None{}:
      found
    case Some{e}:
      match e:
        case A.expr_count_star{}:
          True{}
        case A.expr_function{+name, Nil{}, _}:
          Bool.or(ST.is_aggregate(String.to_lower(name)), found)
        case A.expr_function{+name, arg <> rest, +distinct}:
          Bool.pick(Bool, ST.is_aggregate(String.to_lower(name)), True{}, agg_in(Some{A.expr_function{name, rest, distinct}}, agg_in(Some{arg}, found)))
        case A.expr_property{base, _}:
          agg_in(Some{base}, found)
        case A.expr_label_test{base, _}:
          agg_in(Some{base}, found)
        case A.expr_index{base, index}:
          agg_in(Some{base}, agg_in(Some{index}, found))
        case A.expr_slice{base, start, end, step}:
          agg_in(Some{base}, agg_in(start, agg_in(end, agg_in(step, found))))
        case A.expr_unary{_, arg}:
          agg_in(Some{arg}, found)
        case A.expr_binary{_, left, right}:
          agg_in(Some{left}, agg_in(Some{right}, found))
        case A.expr_case{input, Nil{}, fallback}:
          agg_in(input, agg_in(fallback, found))
        case A.expr_case{input, A.cypher_case_branch{branch_input, when, then} <> rest, fallback}:
          agg_in(branch_input, agg_in(Some{when}, agg_in(Some{then}, agg_in(Some{A.expr_case{input, rest, fallback}}, found))))
        case A.expr_list{Nil{}}:
          found
        case A.expr_list{item <> rest}:
          agg_in(Some{A.expr_list{rest}}, agg_in(Some{item}, found))
        case A.expr_map{Nil{}}:
          found
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          agg_in(Some{A.expr_map{rest}}, agg_in(Some{value}, found))
        case A.expr_list_comprehension{_, list, where_expr, projection}:
          agg_in(Some{list}, agg_in(Some{projection}, agg_in(where_expr, found)))
        case A.expr_quantifier{_, _, list, where_expr}:
          agg_in(Some{list}, agg_in(Some{where_expr}, found))
        case A.expr_reduce{_, init, _, list, expression}:
          agg_in(Some{init}, agg_in(Some{list}, agg_in(Some{expression}, found)))
        # not looked into: a pattern, where sx refuses every aggregation
        case _:
          found

def expr_has_aggregate(+expr: A.CypherExpr) -> Bool:
  agg_in(Some{expr}, False{})

def expr_name(+expr: A.CypherExpr) -> String:
  PRJ.projection_expr_name(expr)

# Every variable or property access outside an aggregate must be a grouping
# key (a projected non-aggregate expression, or for ORDER BY a column).
# ok: the parts so far were; a structural recursion on the expression, as agg_in
def grouping_in(m: Maybe<&2, A.CypherExpr>, +keys: List<&2, String>, +ok: Bool) -> Bool:
  match m:
    case None{}:
      ok
    case Some{+e}:
      match e:
        case A.expr_count_star{}:
          ok
        case A.expr_function{_, Nil{}, _}:
          ok
        case A.expr_function{+name, arg <> rest, +distinct}:
          Bool.pick(Bool, ST.is_aggregate(String.to_lower(name)), ok, grouping_in(Some{A.expr_function{name, rest, distinct}}, keys, grouping_in(Some{arg}, keys, ok)))
        case A.expr_variable{name}:
          Bool.and(ok, List.contains(~String, ~String.eq, keys, name))
        case A.expr_property{base, _}:
          Bool.pick(Bool, List.contains(~String, ~String.eq, keys, expr_name(e)), ok, grouping_in(Some{base}, keys, ok))
        case A.expr_label_test{base, _}:
          grouping_in(Some{base}, keys, ok)
        case A.expr_index{base, index}:
          grouping_in(Some{base}, keys, grouping_in(Some{index}, keys, ok))
        case A.expr_slice{base, start, end, step}:
          grouping_in(Some{base}, keys, grouping_in(start, keys, grouping_in(end, keys, grouping_in(step, keys, ok))))
        case A.expr_unary{_, arg}:
          grouping_in(Some{arg}, keys, ok)
        case A.expr_binary{_, left, right}:
          grouping_in(Some{left}, keys, grouping_in(Some{right}, keys, ok))
        case A.expr_case{input, Nil{}, fallback}:
          grouping_in(input, keys, grouping_in(fallback, keys, ok))
        case A.expr_case{input, A.cypher_case_branch{branch_input, when, then} <> rest, fallback}:
          grouping_in(branch_input, keys, grouping_in(Some{when}, keys, grouping_in(Some{then}, keys, grouping_in(Some{A.expr_case{input, rest, fallback}}, keys, ok))))
        case A.expr_list{item <> rest}:
          grouping_in(Some{A.expr_list{rest}}, keys, grouping_in(Some{item}, keys, ok))
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          grouping_in(Some{A.expr_map{rest}}, keys, grouping_in(Some{value}, keys, ok))
        # aggregates and the opaque expressions (comprehensions, quantifiers,
        # reduce, patterns) are not looked into; nor are leaves
        case _:
          ok

def grouping_ok(+keys: List<&2, String>, +expr: A.CypherExpr) -> Bool:
  grouping_in(Some{expr}, keys, True{})

# --- Expressions: types ---------------------------------------------------------

def sbind(+result: R.CypherEval<ST.SType>, next: ST.SType -> R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{t}:
      next(t)

# the first one's error, else the second's result
def sfirst(first: R.CypherEval<ST.SType>, second: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match first:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{_}:
      second

# the type a table gives, or the error where it gives none
def typed(found: Maybe<&2, ST.SType>, error: R.CypherRuntimeError) -> R.CypherEval<ST.SType>:
  match found:
    case None{}:
      R.eval_error{error}
    case Some{t}:
      R.eval_ok{t}

# a property of a path is a SyntaxError (MatchWhere1 [14]), of another wrong
# value a TypeError (Map1 [6])
def property_error(t: ST.SType) -> R.CypherRuntimeError:
  match t:
    case ST.st_path{}:
      serr("InvalidArgumentType")
    case _:
      terr("InvalidArgumentType")

# How an expression is read: for its value; for its truth (its type must then
# pass sx_test). The other two are the recursion's own: the arguments a call
# has left (test: they are read for their truth), and the parts a pattern has
# left, whose scope already has the pattern's names (outer: without them).
type SRead is Data:
  read_value{}
  read_test{}
  read_args{test: Bool}
  read_within{outer: List<&2, ST.SVar>}

def sx_test(+result: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  sbind(result, t => Bool.pick(R.CypherEval<ST.SType>, ST.may_be_bool(t), R.eval_ok{ST.st_bool{}}, R.eval_error{serr("InvalidArgumentType")}))

def read_of(test: Bool) -> SRead:
  match test:
    case True{}:
      read_test{}
    case False{}:
      read_value{}

# an operand's answer where its truth (test) or its value is read
def sx_operand(test: Bool, result: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match test:
    case True{}:
      sx_test(result)
    case False{}:
      result

# l op r, from the answers of its operands
def sx_binary(logic: Bool, op: A.CypherBinaryOp, left: R.CypherEval<ST.SType>, right: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match logic:
    case True{}:
      sfirst(left, right)
    case False{}:
      sbind(left, t => sbind(right, u => typed(ST.operator_type(op, t, u), serr("InvalidArgumentType"))))

# --- Calls ---

# what a call is, or the argument list that is being walked
type SCall is Data:
  call_args{test: Bool}
  call_plain{}
  call_aggregate{}
  call_shortest{}
  call_refused{detail: String}

def is_one_pattern(args: List<&2, A.CypherExpr>) -> Bool:
  match args:
    case [A.expr_pattern{_}]:
      True{}
    case _:
      False{}

def sx_plain_call(distinct: Bool, rand: Bool) -> SCall:
  match distinct rand:
    case _ True{}:
      call_refused{"NonConstantExpression"}
    case True{} _:
      call_refused{"InvalidAggregation"}
    case _ _:
      call_plain{}

def sx_shortest_call(one_pattern: Bool, distinct: Bool) -> SCall:
  match one_pattern distinct:
    case True{} False{}:
      call_shortest{}
    case _ _:
      call_refused{"UnexpectedSyntax"}

def sx_name_call(kind: ST.SFunction, +name: String, distinct: Bool, args: List<&2, A.CypherExpr>, agg: ST.SAgg) -> SCall:
  match kind:
    case ST.function_aggregate{}:
      call_aggregate{}
    case ST.function_shortest{}:
      sx_shortest_call(is_one_pattern(args), distinct)
    case ST.function_plain{}:
      sx_plain_call(distinct, ST.is_free_rand(name, agg))
    case ST.function_unknown{}:
      call_refused{"UnknownFunction"}

def sx_call(read: SRead, name: String, distinct: Bool, args: List<&2, A.CypherExpr>, agg: ST.SAgg) -> SCall:
  match read:
    case read_args{test}:
      call_args{test}
    case _:
      +lname = String.to_lower(name)
      sx_name_call(ST.function_kind(lname), lname, distinct, args, agg)

def call_reads_test(call: SCall) -> Bool:
  match call:
    case call_args{test}:
      test
    case call_shortest{}:
      True{}
    case _:
      False{}

def call_agg(call: SCall, agg: ST.SAgg) -> ST.SAgg:
  match call:
    case call_aggregate{}:
      ST.sagg_inside{}
    case _:
      agg

def agg_gate(agg: ST.SAgg, +result: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match agg:
    case ST.sagg_forbidden{}:
      R.eval_error{serr("InvalidAggregation")}
    case ST.sagg_inside{}:
      R.eval_error{serr("NestedAggregation")}
    case ST.sagg_allowed{}:
      result

def sx_call_type(name: String, first: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  sbind(first, t => typed(ST.call_type(String.to_lower(name), t), serr("InvalidArgumentType")))

# a call's type from its first argument's (of an argument list, that one)
def sx_called(call: SCall, +name: String, agg: ST.SAgg, +first: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match call:
    case call_args{_}:
      first
    case call_plain{}:
      sx_call_type(name, first)
    case call_aggregate{}:
      agg_gate(agg, sx_call_type(name, first))
    case call_shortest{}:
      sfirst(first, R.eval_ok{ST.st_any{}})
    case call_refused{detail}:
      R.eval_error{serr(detail)}

# --- Patterns ---

def expr_pattern_of(e: A.CypherExpr) -> A.CypherPattern:
  match e:
    case A.expr_pattern{pattern}:
      pattern
    case A.expr_exists{pattern}:
      pattern
    case A.expr_pattern_comprehension{_, pattern, _, _}:
      pattern
    case _:
      A.cypher_pattern{Nil{}}

# the scope with the names of e's pattern, and the one without
def sx_names(read: SRead, e: A.CypherExpr, scope: List<&2, ST.SVar>) -> List<&2, ST.SVar>:
  match read:
    case read_within{_}:
      scope
    case _:
      ST.bind_pattern(expr_pattern_of(e), scope)

def sx_outside(read: SRead, scope: List<&2, ST.SVar>) -> List<&2, ST.SVar>:
  match read:
    case read_within{outer}:
      outer
    case _:
      scope

# a node's or a relationship's property map and inline WHERE, then the rest
def sx_element(props: R.CypherEval<ST.SType>, test: R.CypherEval<ST.SType>, rest: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  sfirst(props, sfirst(sx_test(test), rest))

def sx_bound(bound: Bool, within: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match bound:
    case True{}:
      within
    case False{}:
      R.eval_error{serr("UndefinedVariable")}

# a pattern has a truth and no value, and introduces no name
def sx_tested(read: SRead, scope: List<&2, ST.SVar>, e: A.CypherExpr, within: R.CypherEval<ST.SType>) -> R.CypherEval<ST.SType>:
  match read:
    case read_within{_}:
      within
    case read_test{}:
      sx_bound(ST.bound_in(ST.bind_pattern(expr_pattern_of(e), Nil{}), scope), within)
    case _:
      R.eval_error{serr("UnexpectedSyntax")}

# --- The check ---

# The static type of an expression in a scope, or the error of the first rule
# it breaks: SpecStatic.bend has the rules, and SpecStaticLaws.bend says that
# this decides them. agg: whether an aggregation may stand here.
#
# A structural recursion on the expression (an optional part is passed as it
# is: one that is missing is null). A list of parts is walked with the same
# expression rebuilt with the rest: for a pattern, its first part's first
# relationship and the node after it, or its start node once none is left,
# then the next part.
def sx(m: Maybe<&2, A.CypherExpr>, +scope: List<&2, ST.SVar>, +read: SRead, +agg: ST.SAgg) -> R.CypherEval<ST.SType>:
  match m:
    case None{}:
      R.eval_ok{ST.st_null{}}
    case Some{+e}:
      match e:
        case A.expr_literal{value}:
          R.eval_ok{ST.type_of(value)}
        case A.expr_variable{name}:
          typed(ST.scope_get(name, scope), serr("UndefinedVariable"))
        case A.expr_parameter{_}:
          R.eval_ok{ST.st_any{}}
        case A.expr_property{base, _}:
          sbind(sx(Some{base}, scope, read_value{}, agg), +t => typed(ST.property_type(t), property_error(t)))
        case A.expr_label_test{base, _}:
          sfirst(sx(Some{base}, scope, read_value{}, agg), R.eval_ok{ST.st_bool{}})
        case A.expr_index{base, index}:
          sbind(sx(Some{base}, scope, read_value{}, agg), t => sfirst(sx(Some{index}, scope, read_value{}, agg), typed(ST.index_type(t), terr("InvalidArgumentType"))))
        case A.expr_slice{base, start, end, step}:
          sbind(
            sx(Some{base}, scope, read_value{}, agg),
            t => sfirst(sx(start, scope, read_value{}, agg), sfirst(sx(end, scope, read_value{}, agg), sfirst(sx(step, scope, read_value{}, agg), R.eval_ok{ST.slice_type(t)})))
          )
        case A.expr_unary{A.unary_not{}, arg}:
          sx_test(sx(Some{arg}, scope, read_test{}, agg))
        case A.expr_unary{_, arg}:
          sbind(sx(Some{arg}, scope, read_value{}, agg), t => R.eval_ok{ST.numeric_type(t, ST.st_int{})})
        case A.expr_binary{+op, left, right}:
          +logic = ST.is_logic(op)
          sx_binary(
            logic,
            op,
            sx_operand(logic, sx(Some{left}, scope, read_of(logic), agg)),
            sx_operand(logic, sx(Some{right}, scope, read_of(logic), agg))
          )
        case A.expr_function{+name, Nil{}, distinct}:
          sx_called(sx_call(read, name, distinct, Nil{}, agg), name, agg, R.eval_ok{ST.st_null{}})
        case A.expr_function{+name, +arg <> +rest, +distinct}:
          +call = sx_call(read, name, distinct, arg <> rest, agg)
          +test = call_reads_test(call)
          sx_called(
            call,
            name,
            agg,
            sbind(sx_operand(test, sx(Some{arg}, scope, read_of(test), call_agg(call, agg))), t => sfirst(sx(Some{A.expr_function{name, rest, distinct}}, scope, read_args{test}, call_agg(call, agg)), R.eval_ok{t}))
          )
        case A.expr_case{input, Nil{}, fallback}:
          sfirst(sx(input, scope, read_value{}, agg), sx(fallback, scope, read_value{}, agg))
        case A.expr_case{+input, A.cypher_case_branch{copy, when, then} <> rest, fallback}:
          +test = Maybe.is_none(&2, A.CypherExpr, input)
          sfirst(
            sx(copy, scope, read_value{}, agg),
            sfirst(
              sx_operand(test, sx(Some{when}, scope, read_of(test), agg)),
              sbind(sx(Some{then}, scope, read_value{}, agg), t => sbind(sx(Some{A.expr_case{input, rest, fallback}}, scope, read_value{}, agg), u => R.eval_ok{ST.st_join(t, u)}))
            )
          )
        case A.expr_list{Nil{}}:
          R.eval_ok{ST.st_list{ST.st_null{}}}
        case A.expr_list{head <> rest}:
          sbind(sx(Some{head}, scope, read_value{}, agg), t => sbind(sx(Some{A.expr_list{rest}}, scope, read_value{}, agg), u => R.eval_ok{ST.st_list{ST.st_join(t, ST.st_elem(u))}}))
        case A.expr_map{Nil{}}:
          R.eval_ok{ST.st_map{}}
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          sfirst(sx(Some{value}, scope, read_value{}, agg), sx(Some{A.expr_map{rest}}, scope, read_value{}, agg))
        case A.expr_list_comprehension{+variable, list, where_expr, projection}:
          sbind(
            sx(Some{list}, scope, read_value{}, agg),
            +t => sfirst(
              sx_test(sx(where_expr, ST.bind(variable, ST.st_elem(t), scope), read_test{}, ST.local(agg))),
              sbind(sx(Some{projection}, ST.bind(variable, ST.st_elem(t), scope), read_value{}, ST.local(agg)), u => R.eval_ok{ST.st_list{u}})
            )
          )
        case A.expr_quantifier{_, variable, list, where_expr}:
          sbind(sx(Some{list}, scope, read_value{}, agg), t => sx_test(sx(Some{where_expr}, ST.bind(variable, ST.st_elem(t), scope), read_test{}, ST.local(agg))))
        case A.expr_reduce{accumulator, init, variable, list, expression}:
          sbind(
            sx(Some{init}, scope, read_value{}, agg),
            i => sbind(
              sx(Some{list}, scope, read_value{}, agg),
              t => sbind(sx(Some{expression}, ST.bind(accumulator, ST.st_any{}, ST.bind(variable, ST.st_elem(t), scope)), read_value{}, ST.local(agg)), u => R.eval_ok{ST.st_join(i, u)})
            )
          )
        case A.expr_count_star{}:
          agg_gate(agg, R.eval_ok{ST.st_int{}})
        # a pattern that is tested: whether it has a match
        case A.expr_pattern{A.cypher_pattern{Nil{}}}:
          sx_tested(read, scope, e, R.eval_ok{ST.st_bool{}})
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_tested(read, scope, e, sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, read_within{out}, agg)))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_tested(read, scope, e, sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, read_within{out}, agg))
          ))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_tested(read, scope, e, sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, read_within{out}, agg)))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_tested(read, scope, e, sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, read_within{out}, agg))
          ))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_tested(read, scope, e, sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, read_within{out}, agg)))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_tested(read, scope, e, sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, read_within{out}, agg))
          ))
        # exists(pattern)
        case A.expr_exists{A.cypher_pattern{Nil{}}}:
          R.eval_ok{ST.st_bool{}}
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, read_within{out}, agg))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, read_within{out}, agg))
          )
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, read_within{out}, agg))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, read_within{out}, agg))
          )
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, read_within{out}, agg))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, read_within{out}, agg))
          )
        # a pattern comprehension: its WHERE and projection come after the pattern
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{Nil{}}, +pwhere, +pproj}:
          +all = sx_names(read, e, scope)
          sfirst(
            sx_test(sx(pwhere, all, read_test{}, ST.sagg_forbidden{})),
            sbind(sx(Some{pproj}, all, read_value{}, ST.local(agg)), t => R.eval_ok{ST.st_list{t}})
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, all, read_within{out}, agg))
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}, +pwhere, +pproj}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}, pwhere, pproj}}, all, read_within{out}, agg))
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, all, read_within{out}, agg))
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}, +pwhere, +pproj}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}, pwhere, pproj}}, all, read_within{out}, agg))
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+x, _, +props, +test}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, all, read_within{out}, agg))
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, +r, _, _, +rprops, +rtest}, A.cypher_node_pattern{+x, _, +props, +test}} <> +segments}} <> +ps}, +pwhere, +pproj}:
          +all = sx_names(read, e, scope)
          +out = sx_outside(read, scope)
          sx_element(
            sx(rprops, all, read_value{}, ST.sagg_forbidden{}),
            sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), read_test{}, ST.sagg_forbidden{}),
            sx_element(sx(props, all, read_value{}, ST.sagg_forbidden{}), sx(test, ST.bind_maybe(x, ST.st_node{}, out), read_test{}, ST.sagg_forbidden{}), sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}, pwhere, pproj}}, all, read_within{out}, agg))
          )
        # (their queries are checked when they run)
        case A.expr_exists_subquery{_}:
          R.eval_ok{ST.st_bool{}}
        case A.expr_count_subquery{_}:
          R.eval_ok{ST.st_int{}}
        case _:
          R.eval_error{serr("UnexpectedSyntax")}

# the type of an expression read for its value
def sx_value(+scope: List<&2, ST.SVar>, +agg: ST.SAgg, +expr: A.CypherExpr) -> R.CypherEval<ST.SType>:
  sx(Some{expr}, scope, read_value{}, agg)

# --- Clauses -------------------------------------------------------------------

type SCtx is Data:
  sctx{params: List<&2, String>, procedures: List<&2, PE.CypherProcedure>, standalone: Bool}

def rbind(A: Data, B: Data, +result: R.CypherEval<A>, next: A -> R.CypherEval<B>) -> R.CypherEval<B>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      next(value)

def bind_existing(+compatible: Bool, +scope: List<&2, ST.SVar>) -> R.CypherEval<List<&2, ST.SVar>>:
  Bool.pick(R.CypherEval<List<&2, ST.SVar>>, compatible, R.eval_ok{scope}, R.eval_error{serr("VariableTypeConflict")})

def bind_node(
  +found: Maybe<&2, ST.SType>,
  +mode: SMode,
  +name: String,
  +decorated: Bool,
  +single: Bool,
  +scope: List<&2, ST.SVar>
) -> R.CypherEval<List<&2, ST.SVar>>:
  match found:
    case None{}:
      R.eval_ok{ST.svar{name, ST.st_node{}} <> scope}
    case Some{t}:
      match mode:
        case smode_match{}:
          bind_existing(ST.holds_node(t), scope)
        case smode_create{}:
          Bool.pick(
            R.CypherEval<List<&2, ST.SVar>>,
            Bool.or(decorated, single),
            R.eval_error{serr("VariableAlreadyBound")},
            bind_existing(ST.holds_node(t), scope)
          )

def bind_rel(
  +found: Maybe<&2, ST.SType>,
  +mode: SMode,
  +name: String,
  +varlen: Bool,
  +local: Bool,
  +scope: List<&2, ST.SVar>
) -> R.CypherEval<List<&2, ST.SVar>>:
  match found:
    case None{}:
      R.eval_ok{ST.svar{name, Bool.pick(ST.SType, varlen, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> scope}
    case Some{t}:
      match mode:
        case smode_match{}:
          Bool.pick(
            R.CypherEval<List<&2, ST.SVar>>,
            varlen,
            bind_existing(ST.holds_rels(t), scope),
            Bool.pick(
              R.CypherEval<List<&2, ST.SVar>>,
              local,
              R.eval_error{serr("RelationshipUniquenessViolation")},
              bind_existing(ST.holds_rel(t), scope)
            )
          )
        case smode_create{}:
          R.eval_error{serr("VariableAlreadyBound")}

def bind_path(+name: String, +found: Maybe<&2, ST.SType>, +scope: List<&2, ST.SVar>) -> R.CypherEval<List<&2, ST.SVar>>:
  match found:
    case None{}:
      R.eval_ok{ST.svar{name, ST.st_path{}} <> scope}
    case Some{_}:
      R.eval_error{serr("VariableAlreadyBound")}

def bind_go(
  items: List<&2, SBind>,
  +mode: SMode,
  +scope: List<&2, ST.SVar>,
  +local: List<&2, String>
) -> R.CypherEval<List<&2, ST.SVar>>:
  match items:
    case Nil{}:
      R.eval_ok{scope}
    case sb_node{+name, decorated, single} <> rest:
      rbind(
        List<&2, ST.SVar>,
        List<&2, ST.SVar>,
        bind_node(ST.scope_get(name, scope), mode, name, decorated, single, scope),
        next => bind_go(rest, mode, next, local)
      )
    case sb_rel{+name, varlen} <> rest:
      rbind(
        List<&2, ST.SVar>,
        List<&2, ST.SVar>,
        bind_rel(ST.scope_get(name, scope), mode, name, varlen, List.contains(~String, ~String.eq, local, name), scope),
        next => bind_go(rest, mode, next, name <> local)
      )
    case sb_path{+name} <> rest:
      rbind(
        List<&2, ST.SVar>,
        List<&2, ST.SVar>,
        bind_path(name, ST.scope_get(name, scope), scope),
        next => bind_go(rest, mode, next, local)
      )

def where_check(+scope: List<&2, ST.SVar>, +where_expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<ST.SType>:
  match where_expr:
    case None{}:
      R.eval_ok{ST.st_bool{}}
    case Some{expr}:
      sx_test(sx(Some{expr}, scope, read_test{}, ST.sagg_forbidden{}))

def after_type(+result: R.CypherEval<ST.SType>, +scope: List<&2, ST.SVar>) -> R.CypherEval<List<&2, ST.SVar>>:
  rbind(ST.SType, List<&2, ST.SVar>, result, t => R.eval_ok{scope})

def sc_match_bound(+scope: List<&2, ST.SVar>, +pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<List<&2, ST.SVar>>:
  rbind(
    List<&2, ST.SVar>,
    List<&2, ST.SVar>,
    bind_go(pattern_binds(pattern), smode_match{}, scope, Nil{}),
    +next => after_type(where_check(next, where_expr), next)
  )

# a MATCH pattern's own expressions (its property maps and inline WHEREs) see
# what exists(pattern)'s do
def sc_match(+scope: List<&2, ST.SVar>, +pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<List<&2, ST.SVar>>:
  rbind(
    List<&2, ST.SVar>,
    List<&2, ST.SVar>,
    after_type(sx_value(scope, ST.sagg_forbidden{}, A.expr_exists{pattern}), scope),
    +outer => sc_match_bound(outer, pattern, where_expr)
  )

def sc_create(+scope: List<&2, ST.SVar>, +directed: Bool, +pattern: A.CypherPattern) -> R.CypherEval<List<&2, ST.SVar>>:
  rbind(
    List<&2, ST.SVar>,
    List<&2, ST.SVar>,
    bind_go(pattern_binds(pattern), smode_create{}, scope, Nil{}),
    +next => rbind(
      Bool,
      List<&2, ST.SVar>,
      check_update_rels(directed, pattern_rels(pattern)),
      ok => after_type(sx_value(next, ST.sagg_forbidden{}, A.expr_list{pattern_exprs(pattern)}), next)
    )
  )

def set_item_exprs(items: List<&2, A.CypherSetItem>) -> List<&2, A.CypherExpr>:
  match items:
    case Nil{}:
      Nil{}
    case A.set_property{target, value} <> rest:
      target <> value <> set_item_exprs(rest)
    case A.set_variable{variable, value} <> rest:
      A.expr_variable{variable} <> value <> set_item_exprs(rest)
    case A.set_labels{variable, _} <> rest:
      A.expr_variable{variable} <> set_item_exprs(rest)
    case A.set_label_update{variable, _, value} <> rest:
      A.expr_variable{variable} <> value <> set_item_exprs(rest)
    case A.set_map_append{variable, value} <> rest:
      A.expr_variable{variable} <> value <> set_item_exprs(rest)

def remove_item_exprs(items: List<&2, A.CypherRemoveItem>) -> List<&2, A.CypherExpr>:
  match items:
    case Nil{}:
      Nil{}
    case A.remove_property{target} <> rest:
      target <> remove_item_exprs(rest)
    case A.remove_labels{variable, _} <> rest:
      A.expr_variable{variable} <> remove_item_exprs(rest)

def merge_action_exprs(actions: List<&2, A.CypherMergeAction>) -> List<&2, A.CypherExpr>:
  match actions:
    case Nil{}:
      Nil{}
    case A.merge_on_create{items} <> rest:
      List.append(&2, A.CypherExpr, set_item_exprs(items), merge_action_exprs(rest))
    case A.merge_on_match{items} <> rest:
      List.append(&2, A.CypherExpr, set_item_exprs(items), merge_action_exprs(rest))

def delete_type(+t: ST.SType) -> R.CypherEval<ST.SType>:
  Bool.pick(R.CypherEval<ST.SType>, ST.deletable(t), R.eval_ok{t}, R.eval_error{serr("InvalidArgumentType")})

def delete_check(+scope: List<&2, ST.SVar>, exprs: List<&2, A.CypherExpr>) -> R.CypherEval<ST.SType>:
  match exprs:
    case Nil{}:
      R.eval_ok{ST.st_any{}}
    case expr <> rest:
      sbind(sx_value(scope, ST.sagg_forbidden{}, expr), t => sbind(delete_type(t), t2 => delete_check(scope, rest)))

# --- Projections ---------------------------------------------------------------

def item_is_star(+item: A.CypherReturnItem) -> Bool:
  match item:
    case A.cypher_return_item{A.expr_star{}, _, _}: True{}
    case _: False{}

def items_have_star(items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}: False{}
    case item <> rest: Bool.or(item_is_star(item), items_have_star(rest))

def item_expr(+item: A.CypherReturnItem) -> A.CypherExpr:
  match item:
    case A.cypher_return_item{expression, _, _}: expression

def item_column(+item: A.CypherReturnItem) -> String:
  PRJ.projection_item_name(item)

def item_svar(star: Bool, +scope: List<&2, ST.SVar>, +item: A.CypherReturnItem) -> R.CypherEval<List<&2, ST.SVar>>:
  match star:
    case True{}:
      R.eval_ok{Nil{}}
    case False{}:
      rbind(ST.SType, List<&2, ST.SVar>, sx_value(scope, ST.sagg_allowed{}, item_expr(item)), t => R.eval_ok{[ST.svar{item_column(item), t}]})

def items_svars(+scope: List<&2, ST.SVar>, items: List<&2, A.CypherReturnItem>) -> R.CypherEval<List<&2, ST.SVar>>:
  match items:
    case Nil{}:
      R.eval_ok{Nil{}}
    case +item <> +rest:
      # the item first (its error wins), then the rest, once
      rbind(
        List<&2, ST.SVar>,
        List<&2, ST.SVar>,
        item_svar(item_is_star(item), scope, item),
        head => rbind(List<&2, ST.SVar>, List<&2, ST.SVar>, items_svars(scope, rest), more => R.eval_ok{List.append(&2, ST.SVar, head, more)})
      )

def items_have_aggregate(items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}: False{}
    case item <> rest: Bool.or(expr_has_aggregate(item_expr(item)), items_have_aggregate(rest))

# an aggregating map projection groups by its variable:
# RETURN actor{.name, movies: collect(m.title)} is one row per actor (as in Neo4j)
def mapproj_base_key(expr: A.CypherExpr) -> List<&2, String>:
  match expr:
    case A.expr_function{+name, [A.expr_variable{v}, _], _}:
      Bool.pick(List<&2, String>, String.eq(name, "$mapProjection"), [v], Nil{})
    case _:
      Nil{}

def grouping_keys(items: List<&2, A.CypherReturnItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case +item <> +rest:
      List.append(
        &2,
        String,
        Bool.pick(
          List<&2, String>,
          Bool.or(item_is_star(item), expr_has_aggregate(item_expr(item))),
          mapproj_base_key(item_expr(item)),
          [expr_name(item_expr(item))]
        ),
        grouping_keys(rest)
      )

def items_grouping_ok(+keys: List<&2, String>, items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}:
      True{}
    case +item <> rest:
      Bool.and(
        Bool.pick(Bool, expr_has_aggregate(item_expr(item)), grouping_ok(keys, item_expr(item)), True{}),
        items_grouping_ok(keys, rest)
      )

def item_pairs(items: List<&2, A.CypherReturnItem>) -> List<&2, SPair>:
  match items:
    case Nil{}:
      Nil{}
    case +item <> +rest:
      +name = expr_name(item_expr(item))
      List.append(
        &2,
        SPair,
        Bool.pick(
          List<&2, SPair>,
          Bool.or(item_is_star(item), String.eq(name, "")),
          Nil{},
          [spair{name, item_column(item)}]
        ),
        item_pairs(rest)
      )

def item_explicit_names(items: List<&2, A.CypherReturnItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_return_item{_, Some{alias}, _} <> rest:
      alias <> item_explicit_names(rest)
    case A.cypher_return_item{A.expr_variable{name}, None{}, _} <> rest:
      name <> item_explicit_names(rest)
    case _ <> rest:
      item_explicit_names(rest)

def items_unaliased(items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case A.cypher_return_item{_, Some{_}, _} <> rest:
      items_unaliased(rest)
    case A.cypher_return_item{A.expr_variable{_}, None{}, _} <> rest:
      items_unaliased(rest)
    case A.cypher_return_item{A.expr_star{}, None{}, _} <> rest:
      items_unaliased(rest)
    case _ <> rest:
      True{}

def maybe_variable(+found: Maybe<&2, String>, +fallback: A.CypherExpr) -> A.CypherExpr:
  match found:
    case None{}:
      fallback
    case Some{col}:
      A.expr_variable{col}

# at the top of a rewritten part, the part itself is replaced by the column
# that projects it, if any
def rewrite_at(top: Bool, +pairs: List<&2, SPair>, +expr: A.CypherExpr, +rebuilt: A.CypherExpr) -> A.CypherExpr:
  match top:
    case True{}:
      maybe_variable(pair_get(expr_name(expr), pairs), rebuilt)
    case False{}:
      rebuilt

def function_args(+expr: A.CypherExpr) -> List<&2, A.CypherExpr>:
  match expr:
    case A.expr_function{_, args, _}:
      args
    case _:
      Nil{}

# A structural recursion on the expression: a function's arguments and a list's
# items are rewritten each at the top, the rest with the expression rebuilt
# with them (not at the top).
def rewrite_projected(+expr: A.CypherExpr, +pairs: List<&2, SPair>, +top: Bool) -> A.CypherExpr:
  match expr:
    case A.expr_property{base, +name}:
      rewrite_at(top, pairs, expr, A.expr_property{rewrite_projected(base, pairs, True{}), name})
    case A.expr_binary{+op, left, right}:
      rewrite_at(top, pairs, expr, A.expr_binary{op, rewrite_projected(left, pairs, True{}), rewrite_projected(right, pairs, True{})})
    case A.expr_unary{+op, arg}:
      rewrite_at(top, pairs, expr, A.expr_unary{op, rewrite_projected(arg, pairs, True{})})
    case A.expr_index{base, index}:
      rewrite_at(top, pairs, expr, A.expr_index{rewrite_projected(base, pairs, True{}), rewrite_projected(index, pairs, True{})})
    case A.expr_function{+name, Nil{}, +distinct}:
      rewrite_at(top, pairs, expr, A.expr_function{name, Nil{}, distinct})
    case A.expr_function{+name, arg <> rest, +distinct}:
      rewrite_at(
        top,
        pairs,
        expr,
        A.expr_function{name, rewrite_projected(arg, pairs, True{}) <> function_args(rewrite_projected(A.expr_function{name, rest, distinct}, pairs, False{})), distinct}
      )
    case A.expr_list{Nil{}}:
      rewrite_at(top, pairs, expr, A.expr_list{Nil{}})
    case A.expr_list{head <> rest}:
      rewrite_at(top, pairs, expr, A.expr_list{rewrite_projected(head, pairs, True{}) <> PRJ.projection_expr_list_items(rewrite_projected(A.expr_list{rest}, pairs, False{}))})
    case _:
      rewrite_at(top, pairs, expr, expr)

def order_exprs(order: List<&2, A.CypherSortItem>) -> List<&2, A.CypherExpr>:
  match order:
    case Nil{}:
      Nil{}
    case A.cypher_sort_item{expression, _} <> rest:
      expression <> order_exprs(rest)

def order_check(
  +scope: List<&2, ST.SVar>,
  +pairs: List<&2, SPair>,
  +keys: List<&2, String>,
  +aggregating: Bool,
  exprs: List<&2, A.CypherExpr>
) -> R.CypherEval<ST.SType>:
  match exprs:
    case Nil{}:
      R.eval_ok{ST.st_any{}}
    case +expr <> rest:
      Bool.pick(
        R.CypherEval<ST.SType>,
        Bool.and(Bool.not(aggregating), expr_has_aggregate(expr)),
        R.eval_error{serr("InvalidAggregation")},
        sbind(
          sx_value(scope, Bool.pick(ST.SAgg, aggregating, ST.sagg_allowed{}, ST.sagg_forbidden{}), rewrite_projected(expr, pairs, True{})),
          t => Bool.pick(
            R.CypherEval<ST.SType>,
            Bool.or(Bool.not(aggregating), grouping_ok(keys, expr)),
            order_check(scope, pairs, keys, aggregating, rest),
            R.eval_error{serr("AmbiguousAggregationExpression")}
          )
        )
      )

def projection_where_check(
  +scope: List<&2, ST.SVar>,
  +pairs: List<&2, SPair>,
  +where_expr: Maybe<&2, A.CypherExpr>
) -> R.CypherEval<ST.SType>:
  match where_expr:
    case None{}:
      R.eval_ok{ST.st_bool{}}
    case Some{expr}:
      where_check(scope, Some{rewrite_projected(expr, pairs, True{})})

def count_value_check(+value: A.CypherValue) -> R.CypherEval<ST.SType>:
  match value:
    case A.cypher_integer{_}:
      Bool.pick(R.CypherEval<ST.SType>, I.is_negative(value), R.eval_error{serr("NegativeIntegerArgument")}, R.eval_ok{ST.st_int{}})
    case A.cypher_null{}: R.eval_ok{ST.st_any{}}
    case _: R.eval_error{serr("InvalidArgumentType")}

def negated_count_check(+value: A.CypherValue) -> R.CypherEval<ST.SType>:
  match value:
    case A.cypher_integer{_}:
      Bool.pick(R.CypherEval<ST.SType>, I.is_zero(value), R.eval_ok{ST.st_int{}}, R.eval_error{serr("NegativeIntegerArgument")})
    case _: R.eval_error{serr("InvalidArgumentType")}

# SKIP and LIMIT take constant expressions: no variable of the query and
# nothing that reads the graph. The names reduce, list comprehensions and
# quantifiers bind are local, so reduce(s = 0, x IN [1, 2] | s + x) is
# constant and size(()-->()) is not.
def nc_bound_has(+name: String, names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case +other <> rest:
      Bool.pick(Bool, String.eq(name, other), True{}, nc_bound_has(name, rest))

# Whether the expression is not constant: a variable not bound inside it, or a
# part that reads the graph. A structural recursion on it, as agg_in (bound:
# the names bound where it sits; found: an earlier part was not constant).
def nc_in(m: Maybe<&2, A.CypherExpr>, +bound: List<&2, String>, found: Bool) -> Bool:
  match m:
    case None{}:
      found
    case Some{e}:
      match e:
        case A.expr_variable{name}:
          Bool.or(Bool.not(nc_bound_has(name, bound)), found)
        case A.expr_pattern{_}:
          True{}
        case A.expr_exists{_}:
          True{}
        case A.expr_exists_subquery{_}:
          True{}
        case A.expr_count_subquery{_}:
          True{}
        case A.expr_pattern_comprehension{_, _, _, _}:
          True{}
        case A.expr_list_comprehension{+variable, list, where_expr, projection}:
          nc_in(Some{list}, bound, nc_in(Some{projection}, variable <> bound, nc_in(where_expr, variable <> bound, found)))
        case A.expr_quantifier{_, variable, list, where_expr}:
          nc_in(Some{list}, bound, nc_in(Some{where_expr}, variable <> bound, found))
        case A.expr_reduce{accumulator, init, variable, list, expression}:
          nc_in(Some{init}, bound, nc_in(Some{list}, bound, nc_in(Some{expression}, accumulator <> variable <> bound, found)))
        case A.expr_function{+name, arg <> rest, +distinct}:
          nc_in(Some{A.expr_function{name, rest, distinct}}, bound, nc_in(Some{arg}, bound, found))
        case A.expr_property{base, _}:
          nc_in(Some{base}, bound, found)
        case A.expr_label_test{base, _}:
          nc_in(Some{base}, bound, found)
        case A.expr_index{base, index}:
          nc_in(Some{base}, bound, nc_in(Some{index}, bound, found))
        case A.expr_slice{base, start, end, step}:
          nc_in(Some{base}, bound, nc_in(start, bound, nc_in(end, bound, nc_in(step, bound, found))))
        case A.expr_unary{_, arg}:
          nc_in(Some{arg}, bound, found)
        case A.expr_binary{_, left, right}:
          nc_in(Some{left}, bound, nc_in(Some{right}, bound, found))
        case A.expr_case{input, Nil{}, fallback}:
          nc_in(input, bound, nc_in(fallback, bound, found))
        case A.expr_case{input, A.cypher_case_branch{branch_input, when, then} <> rest, fallback}:
          nc_in(branch_input, bound, nc_in(Some{when}, bound, nc_in(Some{then}, bound, nc_in(Some{A.expr_case{input, rest, fallback}}, bound, found))))
        case A.expr_list{item <> rest}:
          nc_in(Some{A.expr_list{rest}}, bound, nc_in(Some{item}, bound, found))
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          nc_in(Some{A.expr_map{rest}}, bound, nc_in(Some{value}, bound, found))
        case _:
          found

def count_expr_value_check(+expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<ST.SType>:
  match expr:
    case Some{A.expr_literal{value}}:
      count_value_check(value)
    case Some{A.expr_unary{A.unary_minus{}, A.expr_literal{value}}}:
      negated_count_check(value)
    case _:
      R.eval_ok{ST.st_any{}}

def count_expr_check(+expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<ST.SType>:
  Bool.pick(
    R.CypherEval<ST.SType>,
    nc_in(expr, Nil{}, False{}),
    R.eval_error{serr("NonConstantExpression")},
    count_expr_value_check(expr)
  )

# after the items, as they are evaluated: ORDER BY, SKIP, LIMIT, then WHERE
def sproj_after(
  +scope: List<&2, ST.SVar>,
  +items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +is_with: Bool,
  +aggregating: Bool,
  +post: List<&2, ST.SVar>
) -> R.CypherEval<List<&2, ST.SVar>>:
  +keys = grouping_keys(items)
  +pairs = item_pairs(items)
  +visible = Bool.pick(List<&2, ST.SVar>, Bool.or(aggregating, distinct), post, List.append(&2, ST.SVar, post, scope))
  Bool.pick(
    R.CypherEval<List<&2, ST.SVar>>,
    Bool.and(aggregating, Bool.not(items_grouping_ok(keys, items))),
    R.eval_error{serr("AmbiguousAggregationExpression")},
    rbind(
      ST.SType,
      List<&2, ST.SVar>,
      order_check(visible, pairs, List.append(&2, String, keys, scope_names(post)), aggregating, order_exprs(order)),
      t1 => rbind(
        ST.SType,
        List<&2, ST.SVar>,
        count_expr_check(skip),
        t2 => rbind(
          ST.SType,
          List<&2, ST.SVar>,
          count_expr_check(limit),
          t3 => rbind(
            ST.SType,
            List<&2, ST.SVar>,
            projection_where_check(visible, pairs, where_expr),
            t4 => Bool.pick(
              R.CypherEval<List<&2, ST.SVar>>,
              Bool.and(is_with, items_unaliased(items)),
              R.eval_error{serr("NoExpressionAlias")},
              Bool.pick(
                R.CypherEval<List<&2, ST.SVar>>,
                names_have_duplicate(item_explicit_names(items)),
                R.eval_error{serr("ColumnNameConflict")},
                R.eval_ok{post}
              )
            )
          )
        )
      )
    )
  )

def sproj(+scope: List<&2, ST.SVar>, +projection: A.CypherProjection, +is_with: Bool) -> R.CypherEval<List<&2, ST.SVar>>:
  match projection:
    case A.cypher_projection{+distinct, +items, +where_expr, order, skip, limit}:
      +star = items_have_star(items)
      +aggregating = items_have_aggregate(items)
      Bool.pick(
        R.CypherEval<List<&2, ST.SVar>>,
        Bool.and(Bool.and(star, Bool.not(is_with)), List.is_empty(&2, ST.SVar, scope)),
        R.eval_error{serr("NoVariablesInScope")},
        rbind(
          List<&2, ST.SVar>,
          List<&2, ST.SVar>,
          items_svars(scope, items),
          +projected => sproj_after(scope, items, distinct, where_expr, order, skip, limit, is_with, aggregating, List.append(&2, ST.SVar, projected, Bool.pick(List<&2, ST.SVar>, star, scope_without(scope_names(projected), scope), Nil{})))
        )
      )

def sc_unwind(+scope: List<&2, ST.SVar>, +expr: A.CypherExpr, +variable: String) -> R.CypherEval<List<&2, ST.SVar>>:
  rbind(
    ST.SType,
    List<&2, ST.SVar>,
    sx_value(scope, ST.sagg_forbidden{}, expr),
    t => Bool.pick(
      R.CypherEval<List<&2, ST.SVar>>,
      scope_has(variable, scope),
      R.eval_error{serr("VariableAlreadyBound")},
      R.eval_ok{ST.svar{variable, ST.st_elem(t)} <> scope}
    )
  )

# --- Procedure calls -------------------------------------------------------------

def proc_inputs(+procedure: PE.CypherProcedure) -> List<&2, String>:
  match procedure:
    case PE.cypher_procedure{_, _, PE.procedure_kind_table{names, _, _, _, _}, _}: names
    case _: Nil{}

def proc_input_types(+procedure: PE.CypherProcedure) -> List<&2, String>:
  match procedure:
    case PE.cypher_procedure{_, _, PE.procedure_kind_table{_, types, _, _, _}, _}: types
    case _: Nil{}

def proc_outputs(+procedure: PE.CypherProcedure) -> List<&2, String>:
  match procedure:
    case PE.cypher_procedure{_, _, _, columns}: columns

def args_implicit(+args: List<&2, A.CypherExpr>) -> Bool:
  match args:
    case [A.expr_star{}]: True{}
    case _: False{}

def yields_star(+items: List<&2, A.CypherYieldItem>) -> Bool:
  match items:
    case [A.cypher_yield_item{name, _}]: String.eq(name, "*")
    case _: False{}

def names_svars(names: List<&2, String>, +rest: List<&2, ST.SVar>) -> List<&2, ST.SVar>:
  match names:
    case Nil{}:
      rest
    case name <> more:
      ST.svar{name, ST.st_any{}} <> names_svars(more, rest)

def names_any_in(names: List<&2, String>, +scope: List<&2, ST.SVar>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case name <> more:
      Bool.or(scope_has(name, scope), names_any_in(more, scope))

def names_missing(names: List<&2, String>, +params: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case +name <> more:
      Bool.or(Bool.not(List.contains(~String, ~String.eq, params, name)), names_missing(more, params))

def type_accepts(+declared: String, +t: ST.SType) -> Bool:
  +base = String.to_upper(PE.procedure_type_base(declared))
  Bool.pick(
    Bool,
    String.eq(base, "INTEGER"),
    ST.tag_in(t, [0, 1, 3]),
    Bool.pick(
      Bool,
      Bool.or(String.eq(base, "FLOAT"), String.eq(base, "NUMBER")),
      ST.tag_in(t, [0, 1, 3, 4]),
      Bool.pick(
        Bool,
        String.eq(base, "STRING"),
        ST.tag_in(t, [0, 1, 5]),
        Bool.pick(Bool, String.eq(base, "BOOLEAN"), ST.tag_in(t, [0, 1, 2]), True{})
      )
    )
  )

def call_args_check(args: List<&2, A.CypherExpr>, types: List<&2, String>, +scope: List<&2, ST.SVar>) -> R.CypherEval<ST.SType>:
  match args types:
    case Nil{} _:
      R.eval_ok{ST.st_any{}}
    case arg <> rest Nil{}:
      sbind(sx_value(scope, ST.sagg_forbidden{}, arg), t => call_args_check(rest, Nil{}, scope))
    case arg <> rest declared <> more:
      sbind(
        sx_value(scope, ST.sagg_forbidden{}, arg),
        t => Bool.pick(
          R.CypherEval<ST.SType>,
          type_accepts(declared, t),
          call_args_check(rest, more, scope),
          R.eval_error{serr("InvalidArgumentType")}
        )
      )

def call_arguments_check(
  +params: List<&2, String>,
  +scope: List<&2, ST.SVar>,
  +inputs: List<&2, String>,
  +types: List<&2, String>,
  +args: List<&2, A.CypherExpr>
) -> R.CypherEval<ST.SType>:
  Bool.pick(
    R.CypherEval<ST.SType>,
    args_implicit(args),
    Bool.pick(
      R.CypherEval<ST.SType>,
      names_missing(inputs, params),
      R.eval_error{R.runtime_semantic_error{"ParameterMissing", "MissingParameter"}},
      R.eval_ok{ST.st_any{}}
    ),
    Bool.pick(
      R.CypherEval<ST.SType>,
      Nat.is_eq(List.length(&2, A.CypherExpr, args), List.length(&2, String, inputs)),
      call_args_check(args, types, scope),
      R.eval_error{serr("InvalidNumberOfArguments")}
    )
  )

def call_yield_scope(
  +scope: List<&2, ST.SVar>,
  +names: List<&2, String>,
  +where_expr: Maybe<&2, A.CypherExpr>
) -> R.CypherEval<List<&2, ST.SVar>>:
  Bool.pick(
    R.CypherEval<List<&2, ST.SVar>>,
    Bool.or(names_have_duplicate(names), names_any_in(names, scope)),
    R.eval_error{serr("VariableAlreadyBound")},
    after_type(where_check(names_svars(names, scope), where_expr), names_svars(names, scope))
  )

def yields_none_outputs(outputs: List<&2, String>) -> Bool:
  match outputs:
    case Nil{}: True{}
    case _: False{}

def yields_none(items: List<&2, A.CypherYieldItem>) -> Bool:
  match items:
    case Nil{}: True{}
    case _: False{}

def sc_call_found(
  +standalone: Bool,
  +found: Maybe<&2, PE.CypherProcedure>,
  +params: List<&2, String>,
  +scope: List<&2, ST.SVar>,
  +args: List<&2, A.CypherExpr>,
  +yields: List<&2, A.CypherYieldItem>,
  +where_expr: Maybe<&2, A.CypherExpr>
) -> R.CypherEval<List<&2, ST.SVar>>:
  match found:
    case None{}:
      R.eval_error{R.runtime_semantic_error{"ProcedureError", "ProcedureNotFound"}}
    # inside a query, a procedure with outputs must name them with YIELD
    case Some{+procedure}:
      Bool.pick(
        R.CypherEval<List<&2, ST.SVar>>,
        Bool.and(Bool.and(Bool.not(standalone), yields_none(yields)), Bool.not(yields_none_outputs(proc_outputs(procedure)))),
        R.eval_error{serr("UndefinedVariable")},
        rbind(
          ST.SType,
          List<&2, ST.SVar>,
          call_arguments_check(params, scope, proc_inputs(procedure), proc_input_types(procedure), args),
          t => call_yield_scope(
            scope,
            Bool.pick(List<&2, String>, yields_star(yields), proc_outputs(procedure), A.yield_columns(yields)),
            where_expr
          )
        )
      )

def sc_call(+ctx: SCtx, +scope: List<&2, ST.SVar>, +call: A.CypherProcedureCall) -> R.CypherEval<List<&2, ST.SVar>>:
  match ctx:
    case sctx{params, procedures, standalone}:
      match call:
        case A.cypher_procedure_call{_, _, +args, +yields, where_expr}:
          Bool.pick(
            R.CypherEval<List<&2, ST.SVar>>,
            Bool.or(standalone, Bool.not(args_implicit(args))),
            Bool.pick(
              R.CypherEval<List<&2, ST.SVar>>,
              Bool.or(standalone, Bool.not(yields_star(yields))),
              sc_call_found(standalone, PE.procedure_find(call, procedures), params, scope, args, yields, where_expr),
              R.eval_error{serr("UnexpectedSyntax")}
            ),
            R.eval_error{serr("InvalidArgumentPassingMode")}
          )

# --- Queries -------------------------------------------------------------------

def sq_clause(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, +ctx: SCtx, +scope: List<&2, ST.SVar>, clause: A.CypherQueryClause) -> R.CypherEval<List<&2, ST.SVar>>:
  match clause:
    case A.clause_reading{A.clause_match{_, pattern, where_expr}}:
      sc_match(scope, pattern, where_expr)
    case A.clause_reading{A.clause_mandatory_match{pattern, where_expr}}:
      sc_match(scope, pattern, where_expr)
    case A.clause_reading{A.clause_unwind{expr, variable}}:
      sc_unwind(scope, expr, variable)
    case A.clause_reading{A.clause_with{projection}}:
      sproj(scope, projection, True{})
    case A.clause_reading{A.clause_call{call}}:
      sc_call(ctx, scope, call)
    case A.clause_reading{A.clause_subquery{tokens}}:
      hook(ctx, scope, tokens)
    case A.clause_updating{A.clause_create{pattern}}:
      sc_create(scope, True{}, pattern)
    case A.clause_updating{A.clause_merge{pattern, actions}}:
      rbind(
        List<&2, ST.SVar>,
        List<&2, ST.SVar>,
        sc_create(scope, False{}, pattern),
        +next => after_type(sx_value(next, ST.sagg_forbidden{}, A.expr_list{merge_action_exprs(actions)}), next)
      )
    case A.clause_updating{A.clause_set{items}}:
      after_type(sx_value(scope, ST.sagg_forbidden{}, A.expr_list{set_item_exprs(items)}), scope)
    case A.clause_updating{A.clause_delete{_, exprs}}:
      after_type(delete_check(scope, exprs), scope)
    case A.clause_updating{A.clause_remove{items}}:
      after_type(sx_value(scope, ST.sagg_forbidden{}, A.expr_list{remove_item_exprs(items)}), scope)
    case A.clause_updating{A.clause_foreach{_, _, _}}:
      R.eval_ok{scope}

# sq_all: every clause, in order; sq_one: only the first; sq_body: the first is
# a FOREACH whose list is checked: its updates left are checked in order from
# scope, then (all) the clauses after it from outer, or (not all) outer is the
# result
type SqMode is Data:
  sq_all{}
  sq_one{}
  sq_body{outer: List<&2, ST.SVar>, all: Bool}

# A structural recursion on the clauses: a FOREACH's updates are checked one
# by one (sq_one), as the clause list with that update first, and the walk
# goes on with the FOREACH rebuilt with the updates after it (sq_body).
def sq_clauses(
  ~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>,
  clauses: List<&2, A.CypherQueryClause>,
  mode: SqMode,
  +ctx: SCtx,
  +scope: List<&2, ST.SVar>
) -> R.CypherEval<List<&2, ST.SVar>>:
  match clauses:
    case Nil{}:
      R.eval_ok{scope}
    case A.clause_updating{A.clause_foreach{_, list, Nil{}}} <> rest:
      match mode:
        case sq_all{}:
          rbind(ST.SType, List<&2, ST.SVar>, sx_value(scope, ST.sagg_forbidden{}, list), tl => sq_clauses(~hook, rest, sq_all{}, ctx, scope))
        case sq_one{}:
          rbind(ST.SType, List<&2, ST.SVar>, sx_value(scope, ST.sagg_forbidden{}, list), tl => R.eval_ok{scope})
        case sq_body{outer, all}:
          match all:
            case True{}:
              sq_clauses(~hook, rest, sq_all{}, ctx, outer)
            case False{}:
              R.eval_ok{outer}
    case A.clause_updating{A.clause_foreach{+variable, +list, +update <> +updates}} <> +rest:
      match mode:
        case sq_all{}:
          rbind(
            ST.SType,
            List<&2, ST.SVar>,
            sx_value(scope, ST.sagg_forbidden{}, list),
            tl => rbind(
              List<&2, ST.SVar>,
              List<&2, ST.SVar>,
              sq_clauses(~hook, A.clause_updating{update} <> rest, sq_one{}, ctx, ST.svar{variable, ST.st_elem(tl)} <> scope),
              next => sq_clauses(~hook, A.clause_updating{A.clause_foreach{variable, list, updates}} <> rest, sq_body{scope, True{}}, ctx, next)
            )
          )
        case sq_one{}:
          rbind(
            ST.SType,
            List<&2, ST.SVar>,
            sx_value(scope, ST.sagg_forbidden{}, list),
            tl => rbind(
              List<&2, ST.SVar>,
              List<&2, ST.SVar>,
              sq_clauses(~hook, A.clause_updating{update} <> rest, sq_one{}, ctx, ST.svar{variable, ST.st_elem(tl)} <> scope),
              next => sq_clauses(~hook, A.clause_updating{A.clause_foreach{variable, list, updates}} <> rest, sq_body{scope, False{}}, ctx, next)
            )
          )
        case sq_body{+outer, +all}:
          rbind(
            List<&2, ST.SVar>,
            List<&2, ST.SVar>,
            sq_clauses(~hook, A.clause_updating{update} <> rest, sq_one{}, ctx, scope),
            next => sq_clauses(~hook, A.clause_updating{A.clause_foreach{variable, list, updates}} <> rest, sq_body{outer, all}, ctx, next)
          )
    case +clause <> rest:
      match mode:
        case sq_all{}:
          rbind(List<&2, ST.SVar>, List<&2, ST.SVar>, sq_clause(~hook, ctx, scope, clause), next => sq_clauses(~hook, rest, sq_all{}, ctx, next))
        case sq_one{}:
          sq_clause(~hook, ctx, scope, clause)
        case sq_body{_, _}:
          R.eval_ok{scope}

def projection_has_star(+projection: A.CypherProjection) -> Bool:
  match projection:
    case A.cypher_projection{_, items, _, _, _, _}: items_have_star(items)

def sq_projection(+scope: List<&2, ST.SVar>, projection: Maybe<&2, A.CypherProjection>) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  match projection:
    case None{}:
      R.eval_ok{None{}}
    case Some{+selected}:
      rbind(
        List<&2, ST.SVar>,
        Maybe<&2, List<&2, String>>,
        sproj(scope, selected, False{}),
        post => R.eval_ok{Bool.pick(Maybe<&2, List<&2, String>>, projection_has_star(selected), None{}, Some{scope_names(post)})}
      )

def sq_single(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, +ctx: SCtx, clauses: List<&2, A.CypherQueryClause>, projection: Maybe<&2, A.CypherProjection>) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  rbind(
    List<&2, ST.SVar>,
    Maybe<&2, List<&2, String>>,
    sq_clauses(~hook, clauses, sq_all{}, ctx, Nil{}),
    scope => sq_projection(scope, projection)
  )

def strings_eq(left: List<&2, String>, right: List<&2, String>) -> Bool:
  match left right:
    case Nil{} Nil{}:
      True{}
    case a <> ra b <> rb:
      Bool.and(String.eq(a, b), strings_eq(ra, rb))
    case _ _:
      False{}

def columns_match(+left: Maybe<&2, List<&2, String>>, +right: Maybe<&2, List<&2, String>>) -> Bool:
  match left right:
    case Some{a} Some{b}:
      strings_eq(a, b)
    case _ _:
      True{}

def sq_branch(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, +ctx: SCtx, query: A.CypherQuery) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  match query:
    case A.query_single{clauses, projection}:
      sq_single(~hook, ctx, clauses, projection)
    # (no parse gives a UNION inside a UNION)
    case A.query_union{_, _}:
      R.eval_error{serr("InvalidClauseComposition")}

def sq_union(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, branches: List<&2, A.CypherQuery>, +ctx: SCtx, +previous: Maybe<&2, List<&2, String>>) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  match branches:
    case Nil{}:
      R.eval_ok{previous}
    case branch <> rest:
      rbind(
        Maybe<&2, List<&2, String>>,
        Maybe<&2, List<&2, String>>,
        sq_branch(~hook, ctx, branch),
        +columns => Bool.pick(
          R.CypherEval<Maybe<&2, List<&2, String>>>,
          columns_match(previous, columns),
          sq_union(~hook, rest, ctx, columns),
          R.eval_error{serr("DifferentColumnsInUnion")}
        )
      )

def sq_query(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, +ctx: SCtx, query: A.CypherQuery) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  match query:
    case A.query_single{clauses, projection}:
      sq_single(~hook, ctx, clauses, projection)
    case A.query_union{branches, _}:
      sq_union(~hook, branches, ctx, None{})

def binding_names(params: List<&2, R.CypherBinding>) -> List<&2, String>:
  match params:
    case Nil{}:
      Nil{}
    case R.cypher_binding{name, _} <> rest:
      name <> binding_names(rest)

def query_is_standalone_call(+query: A.CypherQuery) -> Bool:
  match query:
    case A.query_single{[A.clause_reading{A.clause_call{_}}], None{}}:
      True{}
    case _:
      False{}

# --- CALL { subquery } --------------------------------------------------------------
# A branch starts from the outer scope when its first clause is a WITH (which
# imports outer variables), else from an empty scope. A returning subquery adds
# its columns to the outer scope (a column may not rebind an outer variable); a
# unit subquery (no RETURN) leaves the scope as it was. The hooks unroll the
# nesting depth (a template argument must be a closed name).

def sub_parse_end(token: T.CypherToken, +query: A.CypherQuery) -> Maybe<&2, A.CypherQuery>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      Some{query}
    case _:
      None{}

def sub_parse_clauses(parsed: P.CypherParse<List<&2, A.CypherQueryClause>>) -> Maybe<&2, A.CypherQuery>:
  match parsed:
    case P.parse_error{_, _}:
      None{}
    case P.parse_ok{clauses, next_state}:
      sub_parse_end(P.peek_token(next_state), A.query_single{clauses, None{}})

def sub_parse_full(parsed: P.CypherParse<A.CypherQuery>, +tokens: List<&2, T.CypherToken>) -> Maybe<&2, A.CypherQuery>:
  match parsed:
    case P.parse_ok{query, next_state}:
      sub_parse_end(P.peek_token(next_state), query)
    case P.parse_error{_, _}:
      sub_parse_clauses(QP.parse_query_clauses(P.cypher_parse_state{tokens, 0, 0}))

def sub_parse(+tokens: List<&2, T.CypherToken>) -> Maybe<&2, A.CypherQuery>:
  sub_parse_full(QP.parse_query(P.cypher_parse_state{tokens, 0, 0}), tokens)

def names_bound_in(names: List<&2, String>, +scope: List<&2, ST.SVar>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case name <> rest:
      Bool.or(scope_has(name, scope), names_bound_in(rest, scope))

# the outer scope after the subquery, given the scope its RETURN produced
def sub_join(+outer: List<&2, ST.SVar>, +post: Maybe<&2, List<&2, ST.SVar>>) -> R.CypherEval<List<&2, ST.SVar>>:
  match post:
    case None{}:
      R.eval_ok{outer}
    case Some{+columns}:
      Bool.pick(
        R.CypherEval<List<&2, ST.SVar>>,
        names_bound_in(scope_names(columns), outer),
        R.eval_error{serr("VariableAlreadyBound")},
        R.eval_ok{List.append(&2, ST.SVar, columns, outer)}
      )

def sub_branch_post(+scope: List<&2, ST.SVar>, projection: Maybe<&2, A.CypherProjection>) -> R.CypherEval<Maybe<&2, List<&2, ST.SVar>>>:
  match projection:
    case None{}:
      R.eval_ok{None{}}
    case Some{selected}:
      rbind(List<&2, ST.SVar>, Maybe<&2, List<&2, ST.SVar>>, sproj(scope, selected, False{}), post => R.eval_ok{Some{post}})

def sub_branch(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, +ctx: SCtx, +outer: List<&2, ST.SVar>, branch: A.CypherQuery) -> R.CypherEval<Maybe<&2, List<&2, ST.SVar>>>:
  match branch:
    case A.query_single{+clauses, projection}:
      rbind(
        List<&2, ST.SVar>,
        Maybe<&2, List<&2, ST.SVar>>,
        sq_clauses(~hook, clauses, sq_all{}, ctx, Bool.pick(List<&2, ST.SVar>, A.clauses_lead_with_with(clauses), outer, Nil{})),
        scope => sub_branch_post(scope, projection)
      )
    # (no parse gives a UNION inside a UNION)
    case A.query_union{_, _}:
      R.eval_error{serr("InvalidClauseComposition")}

# the subquery's columns are its first branch's
def sub_keep(first: Maybe<&2, Maybe<&2, List<&2, ST.SVar>>>, +post: Maybe<&2, List<&2, ST.SVar>>) -> Maybe<&2, Maybe<&2, List<&2, ST.SVar>>>:
  match first:
    case None{}:
      Some{post}
    case Some{f}:
      Some{f}

# two branches' columns agree (Union1 [5], Union2 [5])
def sub_same(+a: Maybe<&2, List<&2, ST.SVar>>, +b: Maybe<&2, List<&2, ST.SVar>>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      strings_eq(scope_names(x), scope_names(y))
    case _ _:
      True{}

def sub_agrees(first: Maybe<&2, Maybe<&2, List<&2, ST.SVar>>>, +post: Maybe<&2, List<&2, ST.SVar>>) -> Bool:
  match first:
    case None{}:
      True{}
    case Some{f}:
      sub_same(f, post)

def sub_branches(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, branches: List<&2, A.CypherQuery>, +ctx: SCtx, +outer: List<&2, ST.SVar>, +first: Maybe<&2, Maybe<&2, List<&2, ST.SVar>>>) -> R.CypherEval<List<&2, ST.SVar>>:
  match branches:
    case Nil{}:
      match first:
        case None{}:
          R.eval_ok{outer}
        case Some{post}:
          sub_join(outer, post)
    case branch <> rest:
      rbind(
        Maybe<&2, List<&2, ST.SVar>>,
        List<&2, ST.SVar>,
        sub_branch(~hook, ctx, outer, branch),
        +post => Bool.pick(
          R.CypherEval<List<&2, ST.SVar>>,
          sub_agrees(first, post),
          sub_branches(~hook, rest, ctx, outer, sub_keep(first, post)),
          R.eval_error{serr("DifferentColumnsInUnion")}
        )
      )

def sub_check_query(~hook: SCtx -> List<&2, ST.SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, ST.SVar>>, +ctx: SCtx, +outer: List<&2, ST.SVar>, parsed: Maybe<&2, A.CypherQuery>) -> R.CypherEval<List<&2, ST.SVar>>:
  match parsed:
    case None{}:
      R.eval_error{serr("InvalidSyntax")}
    case Some{A.query_single{clauses, projection}}:
      sub_branches(~hook, [A.query_single{clauses, projection}], ctx, outer, None{})
    case Some{A.query_union{branches, _}}:
      sub_branches(~hook, branches, ctx, outer, None{})

# deeper than the evaluator runs subqueries (QueryEval.subquery_hook_0): refused
def sem_sub_0(ctx: SCtx, scope: List<&2, ST.SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, ST.SVar>>:
  R.eval_error{serr("SubqueryNestedTooDeep")}

def sem_sub_1(ctx: SCtx, scope: List<&2, ST.SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, ST.SVar>>:
  sub_check_query(~sem_sub_0, ctx, scope, sub_parse(tokens))

def sem_sub_2(ctx: SCtx, scope: List<&2, ST.SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, ST.SVar>>:
  sub_check_query(~sem_sub_1, ctx, scope, sub_parse(tokens))

def sem_sub_3(ctx: SCtx, scope: List<&2, ST.SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, ST.SVar>>:
  sub_check_query(~sem_sub_2, ctx, scope, sub_parse(tokens))

def sem_sub_4(ctx: SCtx, scope: List<&2, ST.SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, ST.SVar>>:
  sub_check_query(~sem_sub_3, ctx, scope, sub_parse(tokens))

def sem_sub_5(ctx: SCtx, scope: List<&2, ST.SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, ST.SVar>>:
  sub_check_query(~sem_sub_4, ctx, scope, sub_parse(tokens))

# A query must end with RETURN, an updating clause, or a CALL that yields
# nothing (a void procedure); MATCH (n) CALL p() YIELD x is InvalidClauseComposition.
def clause_ends_query(clause: A.CypherQueryClause) -> Bool:
  match clause:
    case A.clause_updating{_}:
      True{}
    case A.clause_reading{A.clause_call{A.cypher_procedure_call{_, _, _, yields, _}}}:
      yields_none(yields)
    # a unit CALL { } subquery
    case A.clause_reading{A.clause_subquery{_}}:
      True{}
    case _:
      False{}

def clauses_end_ok(clauses: List<&2, A.CypherQueryClause>) -> Bool:
  match clauses:
    case Nil{}:
      True{}
    case [last]:
      clause_ends_query(last)
    case _ <> rest:
      clauses_end_ok(rest)

def query_ends_ok(+query: A.CypherQuery) -> Bool:
  match query:
    case A.query_single{clauses, None{}}:
      clauses_end_ok(clauses)
    case _:
      True{}

# The entry point: Ok when the query passes the analysis, else its error.
def check_query(
  +query: A.CypherQuery,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, PE.CypherProcedure>
) -> R.CypherEval<Bool>:
  Bool.pick(
    R.CypherEval<Bool>,
    Bool.or(query_is_standalone_call(query), query_ends_ok(query)),
    rbind(
      Maybe<&2, List<&2, String>>,
      Bool,
      sq_query(~sem_sub_5, sctx{binding_names(params), procedures, query_is_standalone_call(query)}, query),
      columns => R.eval_ok{True{}}
    ),
    R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidClauseComposition"}}
  )
