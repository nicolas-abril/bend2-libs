import Base
import ./Ast.bend as A
import ./Runtime.bend as R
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
# Unknown types are `st_any`: a check rejects only what is certainly wrong.

# --- Static types ------------------------------------------------------------

type SType is Data:
  st_any{}
  st_null{}
  st_bool{}
  st_int{}
  st_float{}
  st_string{}
  st_list{elem: SType}
  st_map{}
  st_node{}
  st_rel{}
  st_path{}
  # a property value: unknown, but never a node, relationship or path (it can
  # be stored), so binding it as a node or relationship is VariableTypeConflict;
  # everywhere else it behaves as st_any (same tag)
  st_value{}

type SVar is Data:
  svar{name: String, ty: SType}

type SPair is Data:
  spair{key: String, col: String}

type SAgg is Data:
  sagg_forbidden{}
  sagg_allowed{}
  sagg_inside{}

type SBind is Data:
  sb_node{name: String, decorated: Bool, single: Bool}
  sb_rel{name: String, varlen: Bool}
  sb_path{name: String}

type SPred is Data:
  spred{vars: List<&2, SVar>, expr: A.CypherExpr}

type SMode is Data:
  smode_match{}
  smode_create{}

def serr(+detail: String) -> R.CypherRuntimeError:
  R.runtime_semantic_error{"SyntaxError", detail}

def terr(+detail: String) -> R.CypherRuntimeError:
  R.runtime_semantic_error{"TypeError", detail}

def st_tag(+t: SType) -> U32:
  match t:
    case st_any{}: 0
    case st_null{}: 1
    case st_bool{}: 2
    case st_int{}: 3
    case st_float{}: 4
    case st_string{}: 5
    case st_list{_}: 6
    case st_map{}: 7
    case st_node{}: 8
    case st_rel{}: 9
    case st_path{}: 10
    case st_value{}: 0

def st_is_value(+t: SType) -> Bool:
  match t:
    case st_value{}: True{}
    case _: False{}

def st_unify_known(+a: SType, +b: SType) -> SType:
  Bool.pick(SType, U32.is_eq(st_tag(a), st_tag(b)), a, st_any{})

def st_unify(+a: SType, +b: SType) -> SType:
  match a:
    case st_null{}:
      b
    case _:
      match b:
        case st_null{}:
          a
        case _:
          st_unify_known(a, b)

def st_elem(+t: SType) -> SType:
  match t:
    case st_list{elem}:
      elem
    case _:
      st_any{}

# Values that are certainly not booleans (null and unknown pass).
def st_non_boolean(+t: SType) -> Bool:
  match t:
    case st_any{}: False{}
    case st_value{}: False{}
    case st_null{}: False{}
    case st_bool{}: False{}
    case _: True{}

def value_stype(+value: A.CypherValue) -> SType:
  match value:
    case A.cypher_null{}: st_null{}
    case A.cypher_bool{_}: st_bool{}
    case A.cypher_integer{_}: st_int{}
    case A.cypher_float{_}: st_float{}
    case A.cypher_string{_}: st_string{}
    case A.cypher_list{items}:
      match items:
        case Nil{}:
          st_list{st_any{}}
        case +head <> +rest:
          match rest:
            case Nil{}:
              st_list{value_stype(head)}
            case _:
              st_list{st_unify(value_stype(head), st_elem(value_stype(A.cypher_list{rest})))}
    case A.cypher_map{_}: st_map{}
    case A.cypher_node{_}: st_node{}
    case A.cypher_relationship{_}: st_rel{}
    case A.cypher_path{_}: st_path{}
    case _: st_any{}

# --- Scope -------------------------------------------------------------------

def scope_get(+name: String, scope: List<&2, SVar>) -> Maybe<&2, SType>:
  match scope:
    case Nil{}:
      None{}
    case svar{key, +ty} <> rest:
      Bool.pick(Maybe<&2, SType>, String.eq(key, name), Some{ty}, scope_get(name, rest))

def scope_has(+name: String, scope: List<&2, SVar>) -> Bool:
  match scope:
    case Nil{}:
      False{}
    case svar{key, _} <> rest:
      Bool.or(String.eq(key, name), scope_has(name, rest))

def scope_names(scope: List<&2, SVar>) -> List<&2, String>:
  match scope:
    case Nil{}:
      Nil{}
    case svar{key, _} <> rest:
      key <> scope_names(rest)

def scope_without(+names: List<&2, String>, scope: List<&2, SVar>) -> List<&2, SVar>:
  match scope:
    case Nil{}:
      Nil{}
    case svar{+key, ty} <> +rest:
      List.append(
        &2,
        SVar,
        Bool.pick(List<&2, SVar>, List.contains(~String, ~String.eq, names, key), Nil{}, [svar{key, ty}]),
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

def node_svars(+node: A.CypherNodePattern) -> List<&2, SVar>:
  match node:
    case A.cypher_node_pattern{Some{name}, _, _, _}:
      [svar{name, st_node{}}]
    case _:
      Nil{}

def rel_svars(+rel: A.CypherRelationshipPattern) -> List<&2, SVar>:
  match rel:
    case A.cypher_relationship_pattern{_, Some{name}, _, range, _, _}:
      [svar{name, Bool.pick(SType, range_is_variable(range), st_list{st_rel{}}, st_rel{})}]
    case _:
      Nil{}

def segments_svars(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, SVar>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{rel, node} <> rest:
      List.append(&2, SVar, List.append(&2, SVar, rel_svars(rel), node_svars(node)), segments_svars(rest))

def chain_svars(+chain: A.CypherPatternChain) -> List<&2, SVar>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      List.append(&2, SVar, node_svars(start), segments_svars(segments))

def parts_svars(parts: List<&2, A.CypherPatternPart>) -> List<&2, SVar>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      List.append(&2, SVar, chain_svars(chain), parts_svars(rest))
    case A.pattern_part_named{name, chain} <> rest:
      List.append(&2, SVar, svar{name, st_path{}} <> chain_svars(chain), parts_svars(rest))
    case A.pattern_part_shortest{None{}, _, chain} <> rest:
      List.append(&2, SVar, chain_svars(chain), parts_svars(rest))
    case A.pattern_part_shortest{Some{name}, _, chain} <> rest:
      List.append(&2, SVar, svar{name, st_path{}} <> chain_svars(chain), parts_svars(rest))

def pattern_svars(+pattern: A.CypherPattern) -> List<&2, SVar>:
  match pattern:
    case A.cypher_pattern{parts}:
      parts_svars(parts)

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

def fn_is_aggregate(+name: String) -> Bool:
  match name:
    case "count": True{}
    case "sum": True{}
    case "avg": True{}
    case "min": True{}
    case "max": True{}
    case "collect": True{}
    case "percentilecont": True{}
    case "percentiledisc": True{}
    case "stdev": True{}
    case "stdevp": True{}
    case _: False{}

# Whether an expression has an aggregate call, as a structural recursion on
# it (found: an earlier part had one). An optional part is passed as it is
# (None has none). A list of parts (a function's arguments, a list's items, a
# map's values, CASE branches, the nodes and relationships of a pattern) is
# walked with the same expression rebuilt with the rest.
def agg_in(m: Maybe<&2, A.CypherExpr>, found: Bool) -> Bool:
  match m:
    case None{}:
      found
    case Some{e}:
      match e:
        case A.expr_count_star{}:
          True{}
        case A.expr_function{+name, Nil{}, _}:
          Bool.or(fn_is_aggregate(String.to_lower(name)), found)
        case A.expr_function{+name, arg <> rest, +distinct}:
          Bool.pick(Bool, fn_is_aggregate(String.to_lower(name)), True{}, agg_in(Some{A.expr_function{name, rest, distinct}}, agg_in(Some{arg}, found)))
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
        # a pattern: its first part's start node (once the part has no more
        # relationships), else its first relationship and the node after it
        case A.expr_pattern{A.cypher_pattern{Nil{}}}:
          found
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_pattern{A.cypher_pattern{ps}}},
                found
              )
            )
          )
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_pattern{A.cypher_pattern{ps}}},
                found
              )
            )
          )
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_pattern{A.cypher_pattern{ps}}},
                found
              )
            )
          )
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_exists{A.cypher_pattern{Nil{}}}:
          found
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_exists{A.cypher_pattern{ps}}},
                found
              )
            )
          )
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_exists{A.cypher_pattern{ps}}},
                found
              )
            )
          )
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_exists{A.cypher_pattern{ps}}},
                found
              )
            )
          )
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{Nil{}}, +pwhere, +pproj}:
          agg_in(Some{pproj}, agg_in(pwhere, found))
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}},
                found
              )
            )
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}, +pwhere, +pproj}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}},
                found
              )
            )
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}, +pwhere, +pproj}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}},
                    found
                  )
                )
              )
            )
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          agg_in(
            sp,
            agg_in(
              sq,
              agg_in(
                Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}},
                found
              )
            )
          )
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}, +pwhere, +pproj}:
          agg_in(
            rp,
            agg_in(
              rq,
              agg_in(
                np,
                agg_in(
                  nq,
                  agg_in(
                    Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}},
                    found
                  )
                )
              )
            )
          )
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
          Bool.pick(Bool, fn_is_aggregate(String.to_lower(name)), ok, grouping_in(Some{A.expr_function{name, rest, distinct}}, keys, grouping_in(Some{arg}, keys, ok)))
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

def tag_in(+t: SType, +tags: List<&2, U32>) -> Bool:
  List.contains(~U32, ~U32.is_eq, tags, st_tag(t))

def sbind(+result: R.CypherEval<SType>, next: SType -> R.CypherEval<SType>) -> R.CypherEval<SType>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{t}:
      next(t)

def sx_variable(+name: String, +found: Maybe<&2, SType>) -> R.CypherEval<SType>:
  match found:
    case None{}:
      R.eval_error{serr("UndefinedVariable")}
    case Some{t}:
      R.eval_ok{t}

def property_type(+t: SType) -> R.CypherEval<SType>:
  match t:
    case st_path{}: R.eval_error{serr("InvalidArgumentType")}
    case st_bool{}: R.eval_error{terr("InvalidArgumentType")}
    case st_int{}: R.eval_error{terr("InvalidArgumentType")}
    case st_float{}: R.eval_error{terr("InvalidArgumentType")}
    case st_string{}: R.eval_error{terr("InvalidArgumentType")}
    case st_list{_}: R.eval_error{terr("InvalidArgumentType")}
    # a stored property (or a component of one) is never a node or relationship;
    # a map entry, or a key of a value not known statically, can be one
    case st_node{}: R.eval_ok{st_value{}}
    case st_rel{}: R.eval_ok{st_value{}}
    case st_value{}: R.eval_ok{st_value{}}
    case _: R.eval_ok{st_any{}}

def index_type(+t: SType) -> R.CypherEval<SType>:
  match t:
    case st_bool{}: R.eval_error{terr("InvalidArgumentType")}
    case st_int{}: R.eval_error{terr("InvalidArgumentType")}
    case st_float{}: R.eval_error{terr("InvalidArgumentType")}
    case st_string{}: R.eval_error{terr("InvalidArgumentType")}
    case st_list{elem}: R.eval_ok{elem}
    case _: R.eval_ok{st_any{}}

def slice_type(+t: SType) -> SType:
  match t:
    case st_list{elem}: st_list{elem}
    case st_string{}: st_string{}
    case _: st_any{}

def logic_type(+left: SType, +right: SType) -> R.CypherEval<SType>:
  Bool.pick(
    R.CypherEval<SType>,
    Bool.or(st_non_boolean(left), st_non_boolean(right)),
    R.eval_error{serr("InvalidArgumentType")},
    R.eval_ok{st_bool{}}
  )

def numeric_type(+left: SType, +right: SType) -> SType:
  match left right:
    case st_int{} st_int{}: st_int{}
    case st_int{} st_float{}: st_float{}
    case st_float{} st_int{}: st_float{}
    case st_float{} st_float{}: st_float{}
    case _ _: st_any{}

def add_type(+left: SType, +right: SType) -> SType:
  match left right:
    case st_string{} st_string{}: st_string{}
    case st_list{elem} _: st_list{st_any{}}
    case _ st_list{elem}: st_list{st_any{}}
    case _ _: numeric_type(left, right)

def arithmetic_bad(+t: SType) -> Bool:
  tag_in(t, [2, 5])

def arithmetic_type(+op: A.CypherBinaryOp, +left: SType, +right: SType) -> R.CypherEval<SType>:
  match op:
    case A.binary_add{}:
      R.eval_ok{add_type(left, right)}
    case _:
      Bool.pick(
        R.CypherEval<SType>,
        Bool.or(arithmetic_bad(left), arithmetic_bad(right)),
        R.eval_error{serr("InvalidArgumentType")},
        R.eval_ok{numeric_type(left, right)}
      )

def binary_type(+op: A.CypherBinaryOp, +left: SType, +right: SType) -> R.CypherEval<SType>:
  match op:
    case A.binary_or{}: logic_type(left, right)
    case A.binary_xor{}: logic_type(left, right)
    case A.binary_and{}: logic_type(left, right)
    case A.binary_in{}:
      Bool.pick(R.CypherEval<SType>, tag_in(right, [2, 3, 4, 5, 7, 8, 9, 10]), R.eval_error{serr("InvalidArgumentType")}, R.eval_ok{st_bool{}})
    case A.binary_add{}: arithmetic_type(op, left, right)
    case A.binary_sub{}: arithmetic_type(op, left, right)
    case A.binary_mul{}: arithmetic_type(op, left, right)
    case A.binary_div{}: arithmetic_type(op, left, right)
    case A.binary_mod{}: arithmetic_type(op, left, right)
    case A.binary_pow{}: arithmetic_type(op, left, right)
    case _: R.eval_ok{st_bool{}}

def binary_is_logic(+op: A.CypherBinaryOp) -> Bool:
  match op:
    case A.binary_or{}: True{}
    case A.binary_xor{}: True{}
    case A.binary_and{}: True{}
    case _: False{}

def unary_is_logic(+op: A.CypherUnaryOp) -> Bool:
  match op:
    case A.unary_not{}: True{}
    case _: False{}

def unary_type(+op: A.CypherUnaryOp, +t: SType) -> R.CypherEval<SType>:
  match op:
    case A.unary_not{}:
      Bool.pick(R.CypherEval<SType>, st_non_boolean(t), R.eval_error{serr("InvalidArgumentType")}, R.eval_ok{st_bool{}})
    case _:
      R.eval_ok{numeric_type(t, st_int{})}

def fn_known_names() -> List<&2, String>:
  [
    "abs",
    "acos",
    "all",
    "any",
    "asin",
    "atan",
    "atan2",
    "avg",
    "ceil",
    "coalesce",
    "collect",
    "cos",
    "cot",
    "count",
    "date",
    "datetime",
    "degrees",
    "distance",
    "duration",
    "e",
    "elementid",
    "endnode",
    "exists",
    "exp",
    "floor",
    "haversin",
    "head",
    "id",
    "isempty",
    "isnan",
    "keys",
    "labels",
    "last",
    "left",
    "length",
    "localdatetime",
    "localtime",
    "log",
    "log10",
    "ltrim",
    "max",
    "min",
    "nodes",
    "none",
    "nullif",
    "percentilecont",
    "percentiledisc",
    "pi",
    "point",
    "properties",
    "radians",
    "rand",
    "randomuuid",
    "range",
    "reduce",
    "relationships",
    "replace",
    "reverse",
    "right",
    "round",
    "rtrim",
    "sign",
    "sin",
    "single",
    "size",
    "split",
    "sqrt",
    "startnode",
    "stdev",
    "stdevp",
    "substring",
    "sum",
    "tail",
    "tan",
    "time",
    "timestamp",
    "toboolean",
    "tobooleanlist",
    "tobooleanornull",
    "tofloat",
    "tofloatlist",
    "tofloatornull",
    "tointeger",
    "tointegerlist",
    "tointegerornull",
    "tolower",
    "tostring",
    "tostringlist",
    "tostringornull",
    "toupper",
    "trim",
    "type",
    "valuetype",
    "$mapprojection",
  ]

# shortestPath(pattern) / allShortestPaths(pattern): the pattern argument is not a value
def fn_is_shortest(+name: String) -> Bool:
  Bool.or(String.eq(name, "shortestpath"), String.eq(name, "allshortestpaths"))

def fn_known(+name: String) -> Bool:
  Bool.or(
    List.contains(~String, ~String.eq, fn_known_names(), name),
    Bool.or(Bool.or(E.is_temporal_namespace(name), String.contains(name, ".")), fn_is_shortest(name))
  )

def checked_type(+bad: Bool, +result: SType) -> R.CypherEval<SType>:
  Bool.pick(R.CypherEval<SType>, bad, R.eval_error{serr("InvalidArgumentType")}, R.eval_ok{result})

# The type of a function call from its first argument's type.
def fn_type(+name: String, +arg: SType) -> R.CypherEval<SType>:
  match name:
    case "labels": checked_type(tag_in(arg, [2, 3, 4, 5, 6, 7, 9, 10]), st_list{st_string{}})
    case "type": checked_type(tag_in(arg, [2, 3, 4, 5, 6, 7, 8, 10]), st_string{})
    case "length": checked_type(tag_in(arg, [2, 3, 4, 7, 8, 9]), st_int{})
    case "properties": checked_type(tag_in(arg, [2, 3, 4, 5, 6, 10]), st_map{})
    case "nodes": R.eval_ok{st_list{st_node{}}}
    case "relationships": R.eval_ok{st_list{st_rel{}}}
    case "collect": R.eval_ok{st_list{arg}}
    case "head": R.eval_ok{st_elem(arg)}
    case "last": R.eval_ok{st_elem(arg)}
    case "count": R.eval_ok{st_int{}}
    case "size": checked_type(tag_in(arg, [2, 3, 4, 7, 8, 9, 10]), st_int{})
    case "id": R.eval_ok{st_int{}}
    case "tostring": R.eval_ok{st_string{}}
    case "tointeger": R.eval_ok{st_int{}}
    case "tofloat": R.eval_ok{st_float{}}
    case "toboolean": R.eval_ok{st_bool{}}
    case "startnode": R.eval_ok{st_node{}}
    case "endnode": R.eval_ok{st_node{}}
    case "keys": R.eval_ok{st_list{st_string{}}}
    case "range": R.eval_ok{st_list{st_int{}}}
    case "split": R.eval_ok{st_list{st_string{}}}
    case "tolower": R.eval_ok{st_string{}}
    case "toupper": R.eval_ok{st_string{}}
    case "isempty": checked_type(tag_in(arg, [8, 9, 10]), st_bool{})
    case _: R.eval_ok{st_any{}}

def agg_gate(+agg: SAgg, +result: R.CypherEval<SType>) -> R.CypherEval<SType>:
  match agg:
    case sagg_forbidden{}: R.eval_error{serr("InvalidAggregation")}
    case sagg_inside{}: R.eval_error{serr("NestedAggregation")}
    case sagg_allowed{}: result

def agg_is_inside(+agg: SAgg) -> Bool:
  match agg:
    case sagg_inside{}: True{}
    case _: False{}

def agg_local(+agg: SAgg) -> SAgg:
  match agg:
    case sagg_inside{}: sagg_inside{}
    case _: sagg_forbidden{}

def list_cons_type(+head: SType, +tail: SType, +tail_empty: Bool) -> SType:
  Bool.pick(SType, tail_empty, st_list{head}, st_list{st_unify(head, st_elem(tail))})

def undefined_in(+scope: List<&2, SVar>, vars: List<&2, SVar>) -> Bool:
  match vars:
    case Nil{}:
      False{}
    case svar{name, _} <> rest:
      Bool.or(Bool.not(scope_has(name, scope)), undefined_in(scope, rest))

def path_svars(+name: String) -> List<&2, SVar>:
  Bool.pick(List<&2, SVar>, String.eq(name, ""), Nil{}, [svar{name, st_path{}}])

def node_preds(+node: A.CypherNodePattern) -> List<&2, SPred>:
  match node:
    case A.cypher_node_pattern{_, _, _, Some{expr}}:
      [spred{node_svars(node), expr}]
    case _:
      Nil{}

def segments_preds(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, SPred>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{_, node} <> rest:
      List.append(&2, SPred, node_preds(node), segments_preds(rest))

def parts_preds(parts: List<&2, A.CypherPatternPart>) -> List<&2, SPred>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> rest:
      List.append(&2, SPred, List.append(&2, SPred, node_preds(start), segments_preds(segments)), parts_preds(rest))
    case A.pattern_part_named{_, A.cypher_pattern_chain{start, segments}} <> rest:
      List.append(&2, SPred, List.append(&2, SPred, node_preds(start), segments_preds(segments)), parts_preds(rest))
    case A.pattern_part_shortest{_, _, A.cypher_pattern_chain{start, segments}} <> rest:
      List.append(&2, SPred, List.append(&2, SPred, node_preds(start), segments_preds(segments)), parts_preds(rest))

# a function call: its arguments are checked once, with the flags of its class
# (one recursive call, not one per Bool.pick branch: compiled code evaluates both)
type SFnClass is Data:
  sfn_aggregate{}
  sfn_rand_in_aggregate{}
  sfn_known{}
  sfn_unknown{}

def fn_class(+lname: String, +agg: SAgg) -> SFnClass:
  Bool.pick(
    SFnClass,
    fn_is_aggregate(lname),
    sfn_aggregate{},
    Bool.pick(
      SFnClass,
      Bool.and(String.eq(lname, "rand"), agg_is_inside(agg)),
      sfn_rand_in_aggregate{},
      Bool.pick(SFnClass, fn_known(lname), sfn_known{}, sfn_unknown{})
    )
  )

def fn_class_pred(+c: SFnClass, +lname: String) -> Bool:
  match c:
    case sfn_known{}:
      fn_is_shortest(lname)
    case _:
      False{}

def fn_class_agg(+c: SFnClass, +agg: SAgg) -> SAgg:
  match c:
    case sfn_aggregate{}:
      sagg_inside{}
    case _:
      agg

def sx_fn_finish(c: SFnClass, +lname: String, +agg: SAgg, +targs: R.CypherEval<SType>) -> R.CypherEval<SType>:
  match c:
    case sfn_aggregate{}:
      agg_gate(agg, sbind(targs, t => fn_type(lname, st_elem(t))))
    case sfn_rand_in_aggregate{}:
      R.eval_error{serr("NonConstantExpression")}
    case sfn_known{}:
      sbind(targs, t => fn_type(lname, st_elem(t)))
    case sfn_unknown{}:
      R.eval_error{serr("UnknownFunction")}

# What a call of sx checks: sx_whole the expression; sx_args a function call's
# arguments, as a list; sx_whens / sx_thens a CASE's branch conditions /
# results (the latter as a list); sx_pattern the expressions in a pattern
# (EXISTS, a pattern comprehension); sx_preds a pattern comprehension's node
# predicates, each as a check in the outer scope
type SxMode is Data:
  sx_whole{}
  sx_args{}
  sx_whens{}
  sx_thens{}
  sx_pattern{}
  sx_preds{}

# the first one's error, else the second's result (checks with no state
# between them, where only the first error counts)
def sfirst(+first: R.CypherEval<SType>, second: R.CypherEval<SType>) -> R.CypherEval<SType>:
  match first:
    case R.eval_error{_}:
      first
    case R.eval_ok{_}:
      second

def expr_pattern_of(+expr: A.CypherExpr) -> A.CypherPattern:
  match expr:
    case A.expr_pattern{pattern}:
      pattern
    case A.expr_exists{pattern}:
      pattern
    case A.expr_pattern_comprehension{_, pattern, _, _}:
      pattern
    case _:
      A.cypher_pattern{Nil{}}

# the name a node predicate is checked under: [n IN $any WHERE pred | null]
def pred_var_name(+variable: Maybe<&2, String>) -> String:
  match variable:
    case Some{name}:
      name
    case None{}:
      " "

def branches_empty(+branches: List<&2, A.CypherCaseBranch>) -> Bool:
  match branches:
    case Nil{}:
      True{}
    case _:
      False{}

# a pattern used as a predicate: only where one is allowed, its variables bound
def sx_pattern_gate(+pred: Bool, +scope: List<&2, SVar>, +expr: A.CypherExpr, body: R.CypherEval<SType>) -> R.CypherEval<SType>:
  Bool.pick(
    R.CypherEval<SType>,
    pred,
    Bool.pick(
      R.CypherEval<SType>,
      undefined_in(scope, pattern_svars(expr_pattern_of(expr))),
      R.eval_error{serr("UndefinedVariable")},
      sbind(body, t => R.eval_ok{st_bool{}})
    ),
    R.eval_error{serr("UnexpectedSyntax")}
  )

# A structural recursion on the expression (an optional part is passed as it
# is: None checks nothing). A list of parts is walked with the same expression
# rebuilt with the rest, in a mode that says which parts. A pattern's
# expressions are checked independently of each other, so its walk checks its
# first part's start node at every step (its first error comes first) and
# then the first relationship and the node after it, or the next part.
#
# Its answer is the static type of the expression in the scope. `pred`: the
# expression stands where a truth value is tested, so it may be a pattern: a
# WHERE, an operand of NOT / AND / OR / XOR wherever those stand, the
# conditions of a CASE without an input. Everywhere else a pattern is refused
# (UnexpectedSyntax), but as shortestPath's argument. The flag is about the
# expression itself: each of its parts gets its own. `agg`: whether an
# aggregation is allowed here, or this is inside one.
def sx(
  m: Maybe<&2, A.CypherExpr>,
  mode: SxMode,
  +scope: List<&2, SVar>,
  +pred: Bool,
  +agg: SAgg
) -> R.CypherEval<SType>:
  match m:
    case None{}:
      R.eval_ok{st_any{}}
    case Some{+e}:
      match e:
        case A.expr_literal{value}:
          R.eval_ok{value_stype(value)}
        case A.expr_variable{name}:
          sx_variable(name, scope_get(name, scope))
        case A.expr_parameter{_}:
          R.eval_ok{st_any{}}
        case A.expr_property{base, _}:
          sbind(sx(Some{base}, sx_whole{}, scope, False{}, agg), t => property_type(t))
        case A.expr_label_test{base, _}:
          sbind(sx(Some{base}, sx_whole{}, scope, False{}, agg), t => R.eval_ok{st_bool{}})
        case A.expr_index{base, index}:
          sbind(sx(Some{base}, sx_whole{}, scope, False{}, agg), +tb => sbind(sx(Some{index}, sx_whole{}, scope, False{}, agg), ti => index_type(tb)))
        case A.expr_slice{base, start, end, step}:
          sbind(
            sx(Some{base}, sx_whole{}, scope, False{}, agg),
            +tb => sbind(
              sfirst(sx(start, sx_whole{}, scope, False{}, agg), sfirst(sx(end, sx_whole{}, scope, False{}, agg), sx(step, sx_whole{}, scope, False{}, agg))),
              ti => R.eval_ok{slice_type(tb)}
            )
          )
        case A.expr_unary{+op, arg}:
          sbind(sx(Some{arg}, sx_whole{}, scope, unary_is_logic(op), agg), t => unary_type(op, t))
        case A.expr_binary{+op, left, right}:
          sbind(
            sx(Some{left}, sx_whole{}, scope, binary_is_logic(op), agg),
            +tl => sbind(sx(Some{right}, sx_whole{}, scope, binary_is_logic(op), agg), tr => binary_type(op, tl, tr))
          )
        case A.expr_function{+name, Nil{}, _}:
          match mode:
            case sx_args{}:
              R.eval_ok{st_list{st_any{}}}
            case _:
              +lname = String.to_lower(name)
              sx_fn_finish(fn_class(lname, agg), lname, agg, R.eval_ok{st_list{st_any{}}})
        case A.expr_function{+name, arg <> +rest, +distinct}:
          match mode:
            case sx_args{}:
              sbind(
                sx(Some{arg}, sx_whole{}, scope, pred, agg),
                +th => sbind(sx(Some{A.expr_function{name, rest, distinct}}, sx_args{}, scope, pred, agg), tt => R.eval_ok{list_cons_type(th, tt, list_is_empty(rest))})
              )
            case _:
              +lname = String.to_lower(name)
              +cpred = fn_class_pred(fn_class(lname, agg), lname)
              +cagg = fn_class_agg(fn_class(lname, agg), agg)
              sx_fn_finish(
                fn_class(lname, agg),
                lname,
                agg,
                sbind(
                  sx(Some{arg}, sx_whole{}, scope, cpred, cagg),
                  +th => sbind(sx(Some{A.expr_function{name, rest, distinct}}, sx_args{}, scope, cpred, cagg), tt => R.eval_ok{list_cons_type(th, tt, list_is_empty(rest))})
                )
              )
        case A.expr_case{input, Nil{}, fallback}:
          match mode:
            case sx_whens{}:
              R.eval_ok{st_any{}}
            case sx_thens{}:
              R.eval_ok{st_list{st_any{}}}
            case _:
              sbind(
                sfirst(sx(input, sx_whole{}, scope, False{}, agg), sx(fallback, sx_whole{}, scope, False{}, agg)),
                t0 => R.eval_ok{st_elem(st_list{st_any{}})}
              )
        case A.expr_case{+input, A.cypher_case_branch{branch_input, when, then} <> +rest, +fallback}:
          match mode:
            case sx_whens{}:
              sfirst(sx(branch_input, sx_whole{}, scope, False{}, agg), sfirst(sx(Some{when}, sx_whole{}, scope, pred, agg), sx(Some{A.expr_case{input, rest, fallback}}, sx_whens{}, scope, pred, agg)))
            case sx_thens{}:
              sbind(
                sx(Some{then}, sx_whole{}, scope, pred, agg),
                +th => sbind(sx(Some{A.expr_case{input, rest, fallback}}, sx_thens{}, scope, pred, agg), tt => R.eval_ok{list_cons_type(th, tt, branches_empty(rest))})
              )
            case _:
              +no_input = Maybe.is_none(&2, A.CypherExpr, input)
              sbind(
                sfirst(sx(input, sx_whole{}, scope, False{}, agg), sx(fallback, sx_whole{}, scope, False{}, agg)),
                t0 => sbind(
                  sfirst(sx(branch_input, sx_whole{}, scope, False{}, agg), sfirst(sx(Some{when}, sx_whole{}, scope, no_input, agg), sx(Some{A.expr_case{input, rest, fallback}}, sx_whens{}, scope, no_input, agg))),
                  t1 => sbind(
                    sbind(
                      sx(Some{then}, sx_whole{}, scope, False{}, agg),
                      +th => sbind(sx(Some{A.expr_case{input, rest, fallback}}, sx_thens{}, scope, False{}, agg), tt => R.eval_ok{list_cons_type(th, tt, branches_empty(rest))})
                    ),
                    tt => R.eval_ok{st_elem(tt)}
                  )
                )
              )
        case A.expr_list{Nil{}}:
          R.eval_ok{st_list{st_any{}}}
        case A.expr_list{head <> +rest}:
          sbind(
            sx(Some{head}, sx_whole{}, scope, False{}, agg),
            +th => sbind(sx(Some{A.expr_list{rest}}, sx_whole{}, scope, False{}, agg), tt => R.eval_ok{list_cons_type(th, tt, list_is_empty(rest))})
          )
        case A.expr_map{Nil{}}:
          R.eval_ok{st_map{}}
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          sbind(sx(Some{value}, sx_whole{}, scope, False{}, agg), t => sx(Some{A.expr_map{rest}}, sx_whole{}, scope, False{}, agg))
        case A.expr_list_comprehension{+variable, list, where_expr, projection}:
          sbind(
            sx(Some{list}, sx_whole{}, scope, False{}, agg),
            +tl => sbind(
              sx(where_expr, sx_whole{}, svar{variable, st_elem(tl)} <> scope, True{}, agg_local(agg)),
              tw => sbind(sx(Some{projection}, sx_whole{}, svar{variable, st_elem(tl)} <> scope, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
            )
          )
        case A.expr_count_star{}:
          agg_gate(agg, R.eval_ok{st_int{}})
        case A.expr_reduce{+accumulator, init, +variable, list, expression}:
          sbind(
            sx(Some{init}, sx_whole{}, scope, False{}, agg),
            ti => sbind(
              sx(Some{list}, sx_whole{}, scope, False{}, agg),
              tl => sx(Some{expression}, sx_whole{}, svar{accumulator, st_any{}} <> svar{variable, st_elem(tl)} <> scope, False{}, agg_local(agg))
            )
          )
        case A.expr_quantifier{_, +variable, list, where_expr}:
          sbind(
            sx(Some{list}, sx_whole{}, scope, False{}, agg),
            tl => sbind(sx(Some{where_expr}, sx_whole{}, svar{variable, st_elem(tl)} <> scope, True{}, agg_local(agg)), tw => R.eval_ok{st_bool{}})
          )
        case A.expr_pattern{A.cypher_pattern{Nil{}}}:
          match mode:
            case sx_whole{}:
              sx_pattern_gate(
                pred,
                scope,
                e,
                R.eval_ok{st_any{}}
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          match mode:
            case sx_whole{}:
              sx_pattern_gate(
                pred,
                scope,
                e,
                sfirst(
                  sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, sx_whole{}, scope, pred, agg)
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          match mode:
            case sx_whole{}:
              sx_pattern_gate(
                pred,
                scope,
                e,
                sfirst(
                  sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                            sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_whole{}, scope, pred, agg)
                          )
                        )
                      )
                    )
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          match mode:
            case sx_whole{}:
              sx_pattern_gate(
                pred,
                scope,
                e,
                sfirst(
                  sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, sx_whole{}, scope, pred, agg)
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          match mode:
            case sx_whole{}:
              sx_pattern_gate(
                pred,
                scope,
                e,
                sfirst(
                  sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                            sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_whole{}, scope, pred, agg)
                          )
                        )
                      )
                    )
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          match mode:
            case sx_whole{}:
              sx_pattern_gate(
                pred,
                scope,
                e,
                sfirst(
                  sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, sx_whole{}, scope, pred, agg)
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          match mode:
            case sx_whole{}:
              sx_pattern_gate(
                pred,
                scope,
                e,
                sfirst(
                  sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                            sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_whole{}, scope, pred, agg)
                          )
                        )
                      )
                    )
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_exists{A.cypher_pattern{Nil{}}}:
          match mode:
            case sx_whole{}:
              R.eval_ok{st_bool{}}
            case sx_pattern{}:
              R.eval_ok{st_any{}}
            case _:
              R.eval_ok{st_any{}}
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), scope)
              sbind(
                sfirst(
                  sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                  )
                ),
                t => R.eval_ok{st_bool{}}
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), scope)
              sbind(
                sfirst(
                  sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(rq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(np, sx_whole{}, inner, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(nq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                            sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                          )
                        )
                      )
                    )
                  )
                ),
                t => R.eval_ok{st_bool{}}
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                        )
                      )
                    )
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), scope)
              sbind(
                sfirst(
                  sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                  )
                ),
                t => R.eval_ok{st_bool{}}
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), scope)
              sbind(
                sfirst(
                  sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(rq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(np, sx_whole{}, inner, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(nq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                            sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                          )
                        )
                      )
                    )
                  )
                ),
                t => R.eval_ok{st_bool{}}
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                        )
                      )
                    )
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), scope)
              sbind(
                sfirst(
                  sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                  )
                ),
                t => R.eval_ok{st_bool{}}
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), scope)
              sbind(
                sfirst(
                  sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(rq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(np, sx_whole{}, inner, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(nq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                            sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                          )
                        )
                      )
                    )
                  )
                ),
                t => R.eval_ok{st_bool{}}
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                        )
                      )
                    )
                  )
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{Nil{}}, +pwhere, +pproj}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), List.append(&2, SVar, path_svars(pv), scope))
              sbind(
                sx(pwhere, sx_whole{}, inner, True{}, sagg_forbidden{}),
                t0 => sbind(sx(Some{pproj}, sx_whole{}, inner, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
              )
            case sx_pattern{}:
              R.eval_ok{st_any{}}
            case sx_preds{}:
              R.eval_ok{st_any{}}
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), List.append(&2, SVar, path_svars(pv), scope))
              sbind(
                sfirst(
                  sfirst(
                    sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                  ),
                  sfirst(
                    sx(pwhere, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                      )
                    )
                  )
                ),
                t0 => sbind(sx(Some{pproj}, sx_whole{}, inner, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                )
              )
            case sx_preds{}:
              sfirst(
                sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}, +pwhere, +pproj}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), List.append(&2, SVar, path_svars(pv), scope))
              sbind(
                sfirst(
                  sfirst(
                    sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(nq, sx_whole{}, svar{pred_var_name(nv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                      sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                    )
                  ),
                  sfirst(
                    sx(pwhere, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(rp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(rq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                            sfirst(
                              sx(np, sx_whole{}, inner, True{}, sagg_forbidden{}),
                              sfirst(
                                sx(nq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                                sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                ),
                t0 => sbind(sx(Some{pproj}, sx_whole{}, inner, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                        )
                      )
                    )
                  )
                )
              )
            case sx_preds{}:
              sfirst(
                sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(nq, sx_whole{}, svar{pred_var_name(nv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), List.append(&2, SVar, path_svars(pv), scope))
              sbind(
                sfirst(
                  sfirst(
                    sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                  ),
                  sfirst(
                    sx(pwhere, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                      )
                    )
                  )
                ),
                t0 => sbind(sx(Some{pproj}, sx_whole{}, inner, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                )
              )
            case sx_preds{}:
              sfirst(
                sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}, +pwhere, +pproj}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), List.append(&2, SVar, path_svars(pv), scope))
              sbind(
                sfirst(
                  sfirst(
                    sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(nq, sx_whole{}, svar{pred_var_name(nv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                      sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                    )
                  ),
                  sfirst(
                    sx(pwhere, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(rp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(rq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                            sfirst(
                              sx(np, sx_whole{}, inner, True{}, sagg_forbidden{}),
                              sfirst(
                                sx(nq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                                sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                ),
                t0 => sbind(sx(Some{pproj}, sx_whole{}, inner, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                        )
                      )
                    )
                  )
                )
              )
            case sx_preds{}:
              sfirst(
                sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(nq, sx_whole{}, svar{pred_var_name(nv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, Nil{}}} <> +ps}, +pwhere, +pproj}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), List.append(&2, SVar, path_svars(pv), scope))
              sbind(
                sfirst(
                  sfirst(
                    sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                    sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                  ),
                  sfirst(
                    sx(pwhere, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                      )
                    )
                  )
                ),
                t0 => sbind(sx(Some{pproj}, sx_whole{}, inner, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                )
              )
            case sx_preds{}:
              sfirst(
                sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
              )
            case _:
              R.eval_ok{st_any{}}
        case A.expr_pattern_comprehension{+pv, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+sv, +sl, +sp, +sq}, A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, +rp, +rq}, A.cypher_node_pattern{+nv, _, +np, +nq}} <> +segs}} <> +ps}, +pwhere, +pproj}:
          match mode:
            case sx_whole{}:
              +inner = List.append(&2, SVar, pattern_svars(expr_pattern_of(e)), List.append(&2, SVar, path_svars(pv), scope))
              sbind(
                sfirst(
                  sfirst(
                    sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(nq, sx_whole{}, svar{pred_var_name(nv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                      sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                    )
                  ),
                  sfirst(
                    sx(pwhere, sx_whole{}, inner, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(sp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(sq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(rp, sx_whole{}, inner, True{}, sagg_forbidden{}),
                          sfirst(
                            sx(rq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                            sfirst(
                              sx(np, sx_whole{}, inner, True{}, sagg_forbidden{}),
                              sfirst(
                                sx(nq, sx_whole{}, inner, True{}, sagg_forbidden{}),
                                sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_pattern{}, inner, True{}, sagg_forbidden{})
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                ),
                t0 => sbind(sx(Some{pproj}, sx_whole{}, inner, False{}, agg_local(agg)), tp => R.eval_ok{st_list{tp}})
              )
            case sx_pattern{}:
              sfirst(
                sx(sp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(sq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                  sfirst(
                    sx(rp, sx_whole{}, scope, True{}, sagg_forbidden{}),
                    sfirst(
                      sx(rq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                      sfirst(
                        sx(np, sx_whole{}, scope, True{}, sagg_forbidden{}),
                        sfirst(
                          sx(nq, sx_whole{}, scope, True{}, sagg_forbidden{}),
                          sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_pattern{}, scope, True{}, sagg_forbidden{})
                        )
                      )
                    )
                  )
                )
              )
            case sx_preds{}:
              sfirst(
                sx(sq, sx_whole{}, svar{pred_var_name(sv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                sfirst(
                  sx(nq, sx_whole{}, svar{pred_var_name(nv), st_elem(st_any{})} <> scope, True{}, sagg_forbidden{}),
                  sx(Some{A.expr_pattern_comprehension{pv, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{sv, sl, sp, sq}, segs}} <> ps}, pwhere, pproj}}, sx_preds{}, scope, True{}, sagg_forbidden{})
                )
              )
            case _:
              R.eval_ok{st_any{}}
        case _:
          R.eval_ok{st_any{}}

def sx_default(+scope: List<&2, SVar>, +pred: Bool, +agg: SAgg, +expr: A.CypherExpr) -> R.CypherEval<SType>:
  sx(Some{expr}, sx_whole{}, scope, pred, agg)

# --- Clauses -------------------------------------------------------------------

type SCtx is Data:
  sctx{params: List<&2, String>, procedures: List<&2, PE.CypherProcedure>, standalone: Bool}

def rbind(A: Data, B: Data, +result: R.CypherEval<A>, next: A -> R.CypherEval<B>) -> R.CypherEval<B>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      next(value)

def bind_existing(+compatible: Bool, +scope: List<&2, SVar>) -> R.CypherEval<List<&2, SVar>>:
  Bool.pick(R.CypherEval<List<&2, SVar>>, compatible, R.eval_ok{scope}, R.eval_error{serr("VariableTypeConflict")})

def bind_node(
  +found: Maybe<&2, SType>,
  +mode: SMode,
  +name: String,
  +decorated: Bool,
  +single: Bool,
  +scope: List<&2, SVar>
) -> R.CypherEval<List<&2, SVar>>:
  match found:
    case None{}:
      R.eval_ok{svar{name, st_node{}} <> scope}
    case Some{t}:
      match mode:
        case smode_match{}:
          bind_existing(Bool.and(tag_in(t, [0, 1, 8]), Bool.not(st_is_value(t))), scope)
        case smode_create{}:
          Bool.pick(
            R.CypherEval<List<&2, SVar>>,
            Bool.or(decorated, single),
            R.eval_error{serr("VariableAlreadyBound")},
            bind_existing(Bool.and(tag_in(t, [0, 1, 8]), Bool.not(st_is_value(t))), scope)
          )

def bind_rel(
  +found: Maybe<&2, SType>,
  +mode: SMode,
  +name: String,
  +varlen: Bool,
  +local: Bool,
  +scope: List<&2, SVar>
) -> R.CypherEval<List<&2, SVar>>:
  match found:
    case None{}:
      R.eval_ok{svar{name, Bool.pick(SType, varlen, st_list{st_rel{}}, st_rel{})} <> scope}
    case Some{t}:
      match mode:
        case smode_match{}:
          Bool.pick(
            R.CypherEval<List<&2, SVar>>,
            varlen,
            bind_existing(tag_in(t, [0, 1, 6]), scope),
            Bool.pick(
              R.CypherEval<List<&2, SVar>>,
              Bool.and(local, tag_in(t, [9])),
              R.eval_error{serr("RelationshipUniquenessViolation")},
              bind_existing(Bool.and(tag_in(t, [0, 1, 9]), Bool.not(st_is_value(t))), scope)
            )
          )
        case smode_create{}:
          R.eval_error{serr("VariableAlreadyBound")}

def bind_path(+name: String, +found: Maybe<&2, SType>, +scope: List<&2, SVar>) -> R.CypherEval<List<&2, SVar>>:
  match found:
    case None{}:
      R.eval_ok{svar{name, st_path{}} <> scope}
    case Some{_}:
      R.eval_error{serr("VariableAlreadyBound")}

def bind_go(
  items: List<&2, SBind>,
  +mode: SMode,
  +scope: List<&2, SVar>,
  +local: List<&2, String>
) -> R.CypherEval<List<&2, SVar>>:
  match items:
    case Nil{}:
      R.eval_ok{scope}
    case sb_node{+name, decorated, single} <> rest:
      rbind(
        List<&2, SVar>,
        List<&2, SVar>,
        bind_node(scope_get(name, scope), mode, name, decorated, single, scope),
        next => bind_go(rest, mode, next, local)
      )
    case sb_rel{+name, varlen} <> rest:
      rbind(
        List<&2, SVar>,
        List<&2, SVar>,
        bind_rel(scope_get(name, scope), mode, name, varlen, List.contains(~String, ~String.eq, local, name), scope),
        next => bind_go(rest, mode, next, name <> local)
      )
    case sb_path{+name} <> rest:
      rbind(
        List<&2, SVar>,
        List<&2, SVar>,
        bind_path(name, scope_get(name, scope), scope),
        next => bind_go(rest, mode, next, local)
      )

def where_type(+t: SType) -> R.CypherEval<SType>:
  Bool.pick(R.CypherEval<SType>, st_non_boolean(t), R.eval_error{serr("InvalidArgumentType")}, R.eval_ok{st_bool{}})

def where_check(+scope: List<&2, SVar>, +where_expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<SType>:
  match where_expr:
    case None{}:
      R.eval_ok{st_bool{}}
    case Some{expr}:
      sbind(sx_default(scope, True{}, sagg_forbidden{}, expr), t => where_type(t))

def after_type(+result: R.CypherEval<SType>, +scope: List<&2, SVar>) -> R.CypherEval<List<&2, SVar>>:
  rbind(SType, List<&2, SVar>, result, t => R.eval_ok{scope})

# A node pattern's own WHERE ((n:L WHERE n.x > 1)) sees the variables bound
# before the pattern and the node's own, not the pattern's other variables.
def preds_check(preds: List<&2, SPred>, +scope: List<&2, SVar>) -> R.CypherEval<SType>:
  match preds:
    case Nil{}:
      R.eval_ok{st_bool{}}
    case spred{vars, expr} <> rest:
      sbind(sx_default(List.append(&2, SVar, vars, scope), True{}, sagg_forbidden{}, expr), t => preds_check(rest, scope))

def pattern_preds_check(+pattern: A.CypherPattern, +scope: List<&2, SVar>) -> R.CypherEval<SType>:
  match pattern:
    case A.cypher_pattern{parts}:
      preds_check(parts_preds(parts), scope)

# a MATCH pattern's own expressions: its property maps and inline WHEREs
def match_exprs_check(exprs: List<&2, A.CypherExpr>, +scope: List<&2, SVar>) -> R.CypherEval<SType>:
  match exprs:
    case Nil{}:
      R.eval_ok{st_bool{}}
    case expr <> rest:
      sbind(sx_default(scope, True{}, sagg_forbidden{}, expr), t => match_exprs_check(rest, scope))

def sc_match_bound(+scope: List<&2, SVar>, +pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<List<&2, SVar>>:
  rbind(
    List<&2, SVar>,
    List<&2, SVar>,
    bind_go(pattern_binds(pattern), smode_match{}, scope, Nil{}),
    +next => rbind(
      SType,
      List<&2, SVar>,
      match_exprs_check(pattern_exprs(pattern), next),
      t => after_type(where_check(next, where_expr), next)
    )
  )

def sc_match(+scope: List<&2, SVar>, +pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<List<&2, SVar>>:
  rbind(
    List<&2, SVar>,
    List<&2, SVar>,
    after_type(pattern_preds_check(pattern, scope), scope),
    +outer => sc_match_bound(outer, pattern, where_expr)
  )

def sc_create(+scope: List<&2, SVar>, +directed: Bool, +pattern: A.CypherPattern) -> R.CypherEval<List<&2, SVar>>:
  rbind(
    List<&2, SVar>,
    List<&2, SVar>,
    bind_go(pattern_binds(pattern), smode_create{}, scope, Nil{}),
    +next => rbind(
      Bool,
      List<&2, SVar>,
      check_update_rels(directed, pattern_rels(pattern)),
      ok => after_type(sx_default(next, False{}, sagg_forbidden{}, A.expr_list{pattern_exprs(pattern)}), next)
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

def delete_type(+t: SType) -> R.CypherEval<SType>:
  Bool.pick(R.CypherEval<SType>, tag_in(t, [2, 3, 4, 5, 7]), R.eval_error{serr("InvalidArgumentType")}, R.eval_ok{t})

def delete_check(+scope: List<&2, SVar>, exprs: List<&2, A.CypherExpr>) -> R.CypherEval<SType>:
  match exprs:
    case Nil{}:
      R.eval_ok{st_any{}}
    case expr <> rest:
      sbind(sx_default(scope, False{}, sagg_forbidden{}, expr), t => sbind(delete_type(t), t2 => delete_check(scope, rest)))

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

def item_svar(star: Bool, +scope: List<&2, SVar>, +item: A.CypherReturnItem) -> R.CypherEval<List<&2, SVar>>:
  match star:
    case True{}:
      R.eval_ok{Nil{}}
    case False{}:
      rbind(SType, List<&2, SVar>, sx_default(scope, False{}, sagg_allowed{}, item_expr(item)), t => R.eval_ok{[svar{item_column(item), t}]})

def items_svars(+scope: List<&2, SVar>, items: List<&2, A.CypherReturnItem>) -> R.CypherEval<List<&2, SVar>>:
  match items:
    case Nil{}:
      R.eval_ok{Nil{}}
    case +item <> +rest:
      # the item first (its error wins), then the rest, once
      rbind(
        List<&2, SVar>,
        List<&2, SVar>,
        item_svar(item_is_star(item), scope, item),
        head => rbind(List<&2, SVar>, List<&2, SVar>, items_svars(scope, rest), more => R.eval_ok{List.append(&2, SVar, head, more)})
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
  +scope: List<&2, SVar>,
  +pairs: List<&2, SPair>,
  +keys: List<&2, String>,
  +aggregating: Bool,
  exprs: List<&2, A.CypherExpr>
) -> R.CypherEval<SType>:
  match exprs:
    case Nil{}:
      R.eval_ok{st_any{}}
    case +expr <> rest:
      Bool.pick(
        R.CypherEval<SType>,
        Bool.and(Bool.not(aggregating), expr_has_aggregate(expr)),
        R.eval_error{serr("InvalidAggregation")},
        sbind(
          sx_default(scope, False{}, Bool.pick(SAgg, aggregating, sagg_allowed{}, sagg_forbidden{}), rewrite_projected(expr, pairs, True{})),
          t => Bool.pick(
            R.CypherEval<SType>,
            Bool.or(Bool.not(aggregating), grouping_ok(keys, expr)),
            order_check(scope, pairs, keys, aggregating, rest),
            R.eval_error{serr("AmbiguousAggregationExpression")}
          )
        )
      )

def projection_where_check(
  +scope: List<&2, SVar>,
  +pairs: List<&2, SPair>,
  +where_expr: Maybe<&2, A.CypherExpr>
) -> R.CypherEval<SType>:
  match where_expr:
    case None{}:
      R.eval_ok{st_bool{}}
    case Some{expr}:
      where_check(scope, Some{rewrite_projected(expr, pairs, True{})})

def count_value_check(+value: A.CypherValue) -> R.CypherEval<SType>:
  match value:
    case A.cypher_integer{_}:
      Bool.pick(R.CypherEval<SType>, I.is_negative(value), R.eval_error{serr("NegativeIntegerArgument")}, R.eval_ok{st_int{}})
    case A.cypher_null{}: R.eval_ok{st_any{}}
    case _: R.eval_error{serr("InvalidArgumentType")}

def negated_count_check(+value: A.CypherValue) -> R.CypherEval<SType>:
  match value:
    case A.cypher_integer{_}:
      Bool.pick(R.CypherEval<SType>, I.is_zero(value), R.eval_ok{st_int{}}, R.eval_error{serr("NegativeIntegerArgument")})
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

def count_expr_value_check(+expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<SType>:
  match expr:
    case Some{A.expr_literal{value}}:
      count_value_check(value)
    case Some{A.expr_unary{A.unary_minus{}, A.expr_literal{value}}}:
      negated_count_check(value)
    case _:
      R.eval_ok{st_any{}}

def count_expr_check(+expr: Maybe<&2, A.CypherExpr>) -> R.CypherEval<SType>:
  Bool.pick(
    R.CypherEval<SType>,
    nc_in(expr, Nil{}, False{}),
    R.eval_error{serr("NonConstantExpression")},
    count_expr_value_check(expr)
  )

# after the items, as they are evaluated: ORDER BY, SKIP, LIMIT, then WHERE
def sproj_after(
  +scope: List<&2, SVar>,
  +items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +is_with: Bool,
  +aggregating: Bool,
  +post: List<&2, SVar>
) -> R.CypherEval<List<&2, SVar>>:
  +keys = grouping_keys(items)
  +pairs = item_pairs(items)
  +visible = Bool.pick(List<&2, SVar>, Bool.or(aggregating, distinct), post, List.append(&2, SVar, post, scope))
  Bool.pick(
    R.CypherEval<List<&2, SVar>>,
    Bool.and(aggregating, Bool.not(items_grouping_ok(keys, items))),
    R.eval_error{serr("AmbiguousAggregationExpression")},
    rbind(
      SType,
      List<&2, SVar>,
      order_check(visible, pairs, List.append(&2, String, keys, scope_names(post)), aggregating, order_exprs(order)),
      t1 => rbind(
        SType,
        List<&2, SVar>,
        count_expr_check(skip),
        t2 => rbind(
          SType,
          List<&2, SVar>,
          count_expr_check(limit),
          t3 => rbind(
            SType,
            List<&2, SVar>,
            projection_where_check(visible, pairs, where_expr),
            t4 => Bool.pick(
              R.CypherEval<List<&2, SVar>>,
              Bool.and(is_with, items_unaliased(items)),
              R.eval_error{serr("NoExpressionAlias")},
              Bool.pick(
                R.CypherEval<List<&2, SVar>>,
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

def sproj(+scope: List<&2, SVar>, +projection: A.CypherProjection, +is_with: Bool) -> R.CypherEval<List<&2, SVar>>:
  match projection:
    case A.cypher_projection{+distinct, +items, +where_expr, order, skip, limit}:
      +star = items_have_star(items)
      +aggregating = items_have_aggregate(items)
      Bool.pick(
        R.CypherEval<List<&2, SVar>>,
        Bool.and(Bool.and(star, Bool.not(is_with)), List.is_empty(&2, SVar, scope)),
        R.eval_error{serr("NoVariablesInScope")},
        rbind(
          List<&2, SVar>,
          List<&2, SVar>,
          items_svars(scope, items),
          +projected => sproj_after(scope, items, distinct, where_expr, order, skip, limit, is_with, aggregating, List.append(&2, SVar, projected, Bool.pick(List<&2, SVar>, star, scope_without(scope_names(projected), scope), Nil{})))
        )
      )

def sc_unwind(+scope: List<&2, SVar>, +expr: A.CypherExpr, +variable: String) -> R.CypherEval<List<&2, SVar>>:
  rbind(
    SType,
    List<&2, SVar>,
    sx_default(scope, False{}, sagg_forbidden{}, expr),
    t => Bool.pick(
      R.CypherEval<List<&2, SVar>>,
      scope_has(variable, scope),
      R.eval_error{serr("VariableAlreadyBound")},
      R.eval_ok{svar{variable, st_elem(t)} <> scope}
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

def names_svars(names: List<&2, String>, +rest: List<&2, SVar>) -> List<&2, SVar>:
  match names:
    case Nil{}:
      rest
    case name <> more:
      svar{name, st_any{}} <> names_svars(more, rest)

def names_any_in(names: List<&2, String>, +scope: List<&2, SVar>) -> Bool:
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

def type_accepts(+declared: String, +t: SType) -> Bool:
  +base = String.to_upper(PE.procedure_type_base(declared))
  Bool.pick(
    Bool,
    String.eq(base, "INTEGER"),
    tag_in(t, [0, 1, 3]),
    Bool.pick(
      Bool,
      Bool.or(String.eq(base, "FLOAT"), String.eq(base, "NUMBER")),
      tag_in(t, [0, 1, 3, 4]),
      Bool.pick(
        Bool,
        String.eq(base, "STRING"),
        tag_in(t, [0, 1, 5]),
        Bool.pick(Bool, String.eq(base, "BOOLEAN"), tag_in(t, [0, 1, 2]), True{})
      )
    )
  )

def call_args_check(args: List<&2, A.CypherExpr>, types: List<&2, String>, +scope: List<&2, SVar>) -> R.CypherEval<SType>:
  match args types:
    case Nil{} _:
      R.eval_ok{st_any{}}
    case arg <> rest Nil{}:
      sbind(sx_default(scope, False{}, sagg_forbidden{}, arg), t => call_args_check(rest, Nil{}, scope))
    case arg <> rest declared <> more:
      sbind(
        sx_default(scope, False{}, sagg_forbidden{}, arg),
        t => Bool.pick(
          R.CypherEval<SType>,
          type_accepts(declared, t),
          call_args_check(rest, more, scope),
          R.eval_error{serr("InvalidArgumentType")}
        )
      )

def call_arguments_check(
  +params: List<&2, String>,
  +scope: List<&2, SVar>,
  +inputs: List<&2, String>,
  +types: List<&2, String>,
  +args: List<&2, A.CypherExpr>
) -> R.CypherEval<SType>:
  Bool.pick(
    R.CypherEval<SType>,
    args_implicit(args),
    Bool.pick(
      R.CypherEval<SType>,
      names_missing(inputs, params),
      R.eval_error{R.runtime_semantic_error{"ParameterMissing", "MissingParameter"}},
      R.eval_ok{st_any{}}
    ),
    Bool.pick(
      R.CypherEval<SType>,
      Nat.is_eq(List.length(&2, A.CypherExpr, args), List.length(&2, String, inputs)),
      call_args_check(args, types, scope),
      R.eval_error{serr("InvalidNumberOfArguments")}
    )
  )

def call_yield_scope(
  +scope: List<&2, SVar>,
  +names: List<&2, String>,
  +where_expr: Maybe<&2, A.CypherExpr>
) -> R.CypherEval<List<&2, SVar>>:
  Bool.pick(
    R.CypherEval<List<&2, SVar>>,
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
  +scope: List<&2, SVar>,
  +args: List<&2, A.CypherExpr>,
  +yields: List<&2, A.CypherYieldItem>,
  +where_expr: Maybe<&2, A.CypherExpr>
) -> R.CypherEval<List<&2, SVar>>:
  match found:
    case None{}:
      R.eval_error{R.runtime_semantic_error{"ProcedureError", "ProcedureNotFound"}}
    # inside a query, a procedure with outputs must name them with YIELD
    case Some{+procedure}:
      Bool.pick(
        R.CypherEval<List<&2, SVar>>,
        Bool.and(Bool.and(Bool.not(standalone), yields_none(yields)), Bool.not(yields_none_outputs(proc_outputs(procedure)))),
        R.eval_error{serr("UndefinedVariable")},
        rbind(
          SType,
          List<&2, SVar>,
          call_arguments_check(params, scope, proc_inputs(procedure), proc_input_types(procedure), args),
          t => call_yield_scope(
            scope,
            Bool.pick(List<&2, String>, yields_star(yields), proc_outputs(procedure), A.yield_columns(yields)),
            where_expr
          )
        )
      )

def sc_call(+ctx: SCtx, +scope: List<&2, SVar>, +call: A.CypherProcedureCall) -> R.CypherEval<List<&2, SVar>>:
  match ctx:
    case sctx{params, procedures, standalone}:
      match call:
        case A.cypher_procedure_call{_, _, +args, +yields, where_expr}:
          Bool.pick(
            R.CypherEval<List<&2, SVar>>,
            Bool.or(standalone, Bool.not(args_implicit(args))),
            Bool.pick(
              R.CypherEval<List<&2, SVar>>,
              Bool.or(standalone, Bool.not(yields_star(yields))),
              sc_call_found(standalone, PE.procedure_find(call, procedures), params, scope, args, yields, where_expr),
              R.eval_error{serr("UnexpectedSyntax")}
            ),
            R.eval_error{serr("InvalidArgumentPassingMode")}
          )

# --- Queries -------------------------------------------------------------------

def sq_clause(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, +ctx: SCtx, +scope: List<&2, SVar>, clause: A.CypherQueryClause) -> R.CypherEval<List<&2, SVar>>:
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
        List<&2, SVar>,
        List<&2, SVar>,
        sc_create(scope, False{}, pattern),
        +next => after_type(sx_default(next, False{}, sagg_forbidden{}, A.expr_list{merge_action_exprs(actions)}), next)
      )
    case A.clause_updating{A.clause_set{items}}:
      after_type(sx_default(scope, False{}, sagg_forbidden{}, A.expr_list{set_item_exprs(items)}), scope)
    case A.clause_updating{A.clause_delete{_, exprs}}:
      after_type(delete_check(scope, exprs), scope)
    case A.clause_updating{A.clause_remove{items}}:
      after_type(sx_default(scope, False{}, sagg_forbidden{}, A.expr_list{remove_item_exprs(items)}), scope)
    case A.clause_updating{A.clause_foreach{_, _, _}}:
      R.eval_ok{scope}

# sq_all: every clause, in order; sq_one: only the first; sq_body: the first is
# a FOREACH whose list is checked: its updates left are checked in order from
# scope, then (all) the clauses after it from outer, or (not all) outer is the
# result
type SqMode is Data:
  sq_all{}
  sq_one{}
  sq_body{outer: List<&2, SVar>, all: Bool}

# A structural recursion on the clauses: a FOREACH's updates are checked one
# by one (sq_one), as the clause list with that update first, and the walk
# goes on with the FOREACH rebuilt with the updates after it (sq_body).
def sq_clauses(
  ~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>,
  clauses: List<&2, A.CypherQueryClause>,
  mode: SqMode,
  +ctx: SCtx,
  +scope: List<&2, SVar>
) -> R.CypherEval<List<&2, SVar>>:
  match clauses:
    case Nil{}:
      R.eval_ok{scope}
    case A.clause_updating{A.clause_foreach{_, list, Nil{}}} <> rest:
      match mode:
        case sq_all{}:
          rbind(SType, List<&2, SVar>, sx_default(scope, False{}, sagg_forbidden{}, list), tl => sq_clauses(~hook, rest, sq_all{}, ctx, scope))
        case sq_one{}:
          rbind(SType, List<&2, SVar>, sx_default(scope, False{}, sagg_forbidden{}, list), tl => R.eval_ok{scope})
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
            SType,
            List<&2, SVar>,
            sx_default(scope, False{}, sagg_forbidden{}, list),
            tl => rbind(
              List<&2, SVar>,
              List<&2, SVar>,
              sq_clauses(~hook, A.clause_updating{update} <> rest, sq_one{}, ctx, svar{variable, st_elem(tl)} <> scope),
              next => sq_clauses(~hook, A.clause_updating{A.clause_foreach{variable, list, updates}} <> rest, sq_body{scope, True{}}, ctx, next)
            )
          )
        case sq_one{}:
          rbind(
            SType,
            List<&2, SVar>,
            sx_default(scope, False{}, sagg_forbidden{}, list),
            tl => rbind(
              List<&2, SVar>,
              List<&2, SVar>,
              sq_clauses(~hook, A.clause_updating{update} <> rest, sq_one{}, ctx, svar{variable, st_elem(tl)} <> scope),
              next => sq_clauses(~hook, A.clause_updating{A.clause_foreach{variable, list, updates}} <> rest, sq_body{scope, False{}}, ctx, next)
            )
          )
        case sq_body{+outer, +all}:
          rbind(
            List<&2, SVar>,
            List<&2, SVar>,
            sq_clauses(~hook, A.clause_updating{update} <> rest, sq_one{}, ctx, scope),
            next => sq_clauses(~hook, A.clause_updating{A.clause_foreach{variable, list, updates}} <> rest, sq_body{outer, all}, ctx, next)
          )
    case +clause <> rest:
      match mode:
        case sq_all{}:
          rbind(List<&2, SVar>, List<&2, SVar>, sq_clause(~hook, ctx, scope, clause), next => sq_clauses(~hook, rest, sq_all{}, ctx, next))
        case sq_one{}:
          sq_clause(~hook, ctx, scope, clause)
        case sq_body{_, _}:
          R.eval_ok{scope}

def projection_has_star(+projection: A.CypherProjection) -> Bool:
  match projection:
    case A.cypher_projection{_, items, _, _, _, _}: items_have_star(items)

def sq_projection(+scope: List<&2, SVar>, projection: Maybe<&2, A.CypherProjection>) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  match projection:
    case None{}:
      R.eval_ok{None{}}
    case Some{+selected}:
      rbind(
        List<&2, SVar>,
        Maybe<&2, List<&2, String>>,
        sproj(scope, selected, False{}),
        post => R.eval_ok{Bool.pick(Maybe<&2, List<&2, String>>, projection_has_star(selected), None{}, Some{scope_names(post)})}
      )

def sq_single(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, +ctx: SCtx, clauses: List<&2, A.CypherQueryClause>, projection: Maybe<&2, A.CypherProjection>) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  rbind(
    List<&2, SVar>,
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

def sq_branch(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, +ctx: SCtx, query: A.CypherQuery) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
  match query:
    case A.query_single{clauses, projection}:
      sq_single(~hook, ctx, clauses, projection)
    case A.query_union{_, _}:
      R.eval_ok{None{}}

def sq_union(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, branches: List<&2, A.CypherQuery>, +ctx: SCtx, +previous: Maybe<&2, List<&2, String>>) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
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

def sq_query(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, +ctx: SCtx, query: A.CypherQuery) -> R.CypherEval<Maybe<&2, List<&2, String>>>:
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

def names_bound_in(names: List<&2, String>, +scope: List<&2, SVar>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case name <> rest:
      Bool.or(scope_has(name, scope), names_bound_in(rest, scope))

# the outer scope after the subquery, given the scope its RETURN produced
def sub_join(+outer: List<&2, SVar>, +post: Maybe<&2, List<&2, SVar>>) -> R.CypherEval<List<&2, SVar>>:
  match post:
    case None{}:
      R.eval_ok{outer}
    case Some{+columns}:
      Bool.pick(
        R.CypherEval<List<&2, SVar>>,
        names_bound_in(scope_names(columns), outer),
        R.eval_error{serr("VariableAlreadyBound")},
        R.eval_ok{List.append(&2, SVar, columns, outer)}
      )

def sub_branch_post(+scope: List<&2, SVar>, projection: Maybe<&2, A.CypherProjection>) -> R.CypherEval<Maybe<&2, List<&2, SVar>>>:
  match projection:
    case None{}:
      R.eval_ok{None{}}
    case Some{selected}:
      rbind(List<&2, SVar>, Maybe<&2, List<&2, SVar>>, sproj(scope, selected, False{}), post => R.eval_ok{Some{post}})

def sub_branch(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, +ctx: SCtx, +outer: List<&2, SVar>, branch: A.CypherQuery) -> R.CypherEval<Maybe<&2, List<&2, SVar>>>:
  match branch:
    case A.query_single{+clauses, projection}:
      rbind(
        List<&2, SVar>,
        Maybe<&2, List<&2, SVar>>,
        sq_clauses(~hook, clauses, sq_all{}, ctx, Bool.pick(List<&2, SVar>, A.clauses_lead_with_with(clauses), outer, Nil{})),
        scope => sub_branch_post(scope, projection)
      )
    case A.query_union{_, _}:
      R.eval_ok{None{}}

def maybe_post_is_none(+first: Maybe<&2, Maybe<&2, List<&2, SVar>>>) -> Bool:
  match first:
    case None{}:
      True{}
    case Some{_}:
      False{}

def sub_branches(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, branches: List<&2, A.CypherQuery>, +ctx: SCtx, +outer: List<&2, SVar>, +first: Maybe<&2, Maybe<&2, List<&2, SVar>>>) -> R.CypherEval<List<&2, SVar>>:
  match branches:
    case Nil{}:
      match first:
        case None{}:
          R.eval_ok{outer}
        case Some{post}:
          sub_join(outer, post)
    case branch <> rest:
      rbind(
        Maybe<&2, List<&2, SVar>>,
        List<&2, SVar>,
        sub_branch(~hook, ctx, outer, branch),
        +post => sub_branches(~hook, rest, ctx, outer, Bool.pick(Maybe<&2, Maybe<&2, List<&2, SVar>>>, maybe_post_is_none(first), Some{post}, first))
      )

def sub_check_query(~hook: SCtx -> List<&2, SVar> -> List<&2, T.CypherToken> -> R.CypherEval<List<&2, SVar>>, +ctx: SCtx, +outer: List<&2, SVar>, parsed: Maybe<&2, A.CypherQuery>) -> R.CypherEval<List<&2, SVar>>:
  match parsed:
    case None{}:
      R.eval_error{serr("InvalidSyntax")}
    case Some{A.query_single{clauses, projection}}:
      sub_branches(~hook, [A.query_single{clauses, projection}], ctx, outer, None{})
    case Some{A.query_union{branches, _}}:
      sub_branches(~hook, branches, ctx, outer, None{})

def sem_sub_0(ctx: SCtx, scope: List<&2, SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, SVar>>:
  R.eval_ok{scope}

def sem_sub_1(ctx: SCtx, scope: List<&2, SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, SVar>>:
  sub_check_query(~sem_sub_0, ctx, scope, sub_parse(tokens))

def sem_sub_2(ctx: SCtx, scope: List<&2, SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, SVar>>:
  sub_check_query(~sem_sub_1, ctx, scope, sub_parse(tokens))

def sem_sub_3(ctx: SCtx, scope: List<&2, SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, SVar>>:
  sub_check_query(~sem_sub_2, ctx, scope, sub_parse(tokens))

def sem_sub_4(ctx: SCtx, scope: List<&2, SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, SVar>>:
  sub_check_query(~sem_sub_3, ctx, scope, sub_parse(tokens))

def sem_sub_5(ctx: SCtx, scope: List<&2, SVar>, tokens: List<&2, T.CypherToken>) -> R.CypherEval<List<&2, SVar>>:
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
