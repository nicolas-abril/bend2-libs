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
import ./Semantic.bend as SEM

# The laws of Semantic.bend.

# The analysis verdict of a query text: "ok", "parse" (not parsed), or the
# error's category and detail.
def verdict_of(+result: R.CypherEval<Bool>) -> String:
  match result:
    case R.eval_ok{_}:
      "ok"
    case R.eval_error{R.runtime_semantic_error{category, detail}}:
      category ++ ":" ++ detail
    case R.eval_error{_}:
      "error"

def verdict_parsed(
  +parsed: P.CypherParse<A.CypherQuery>,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PE.CypherProcedure>
) -> String:
  match parsed:
    case P.parse_error{_, _}:
      "parse"
    case P.parse_ok{query, _}:
      verdict_of(SEM.check_query(query, params, procedures))

def verdict(+text: String) -> String:
  verdict_parsed(QP.parse_query_text(text), Nil{}, Nil{})

# n zero literals, then tail
def zeros(n: Nat, +tail: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match n:
    case 0n:
      tail
    case 1n+p:
      zeros(p, A.expr_literal{A.int(0)} <> tail)

def ret_item(+expr: A.CypherExpr, +alias: String) -> A.CypherReturnItem:
  A.cypher_return_item{expr, Some{alias}, ""}

def projection(+items: List<&2, A.CypherReturnItem>) -> A.CypherProjection:
  A.cypher_projection{False{}, items, None{}, Nil{}, None{}, None{}}

def with_a(n: Nat, +tail: List<&2, A.CypherQueryClause>) -> List<&2, A.CypherQueryClause>:
  match n:
    case 0n:
      tail
    case 1n+p:
      with_a(p, A.clause_reading{A.clause_with{projection([ret_item(A.expr_variable{"a"}, "a")])}} <> tail)

def verdict_ast(+query: A.CypherQuery) -> String:
  verdict_of(SEM.check_query(query, Nil{}, Nil{}))

# --- Laws ----------------------------------------------------------------------

law kinds_conflict_across_clauses:
  {[
    verdict("MATCH ()-[r]-() MATCH (r) RETURN r"),
    verdict("MATCH p = (p)-[]-() RETURN p"),
    verdict("WITH true AS n MATCH (n) RETURN n"),
    verdict("MATCH (a)-[r]->()-[r]->(a) RETURN r"),
    verdict("MATCH (a) CREATE (a)"),
    verdict("MATCH (a)-[r]->(b) CREATE (a)-[:T]->(b)")
  ] == [
    "SyntaxError:VariableTypeConflict",
    "SyntaxError:VariableAlreadyBound",
    "SyntaxError:VariableTypeConflict",
    "SyntaxError:RelationshipUniquenessViolation",
    "SyntaxError:VariableAlreadyBound",
    "ok"
  ] : List<&2, String>}

def kinds_conflict_across_clauses():
  {==}

# SKIP/LIMIT: the names of reduce and comprehensions are local, the graph is
# not constant. A property of a node is never a node; a map entry can be one.
law constants_and_stored_values:
  {[
    verdict("MATCH (p) RETURN p LIMIT reduce(s = 0, x IN [0, 2] | s + x)"),
    verdict("MATCH (p) RETURN p SKIP size([x IN [1, 2] WHERE x > 1])"),
    verdict("MATCH (p) RETURN p LIMIT size(()-->())"),
    verdict("MATCH (p) RETURN p LIMIT reduce(s = 0, x IN [0, 2] | s + p.k)"),
    verdict("MATCH (a) WITH {k: a} AS map WITH map.k AS nd MATCH (b)<--(nd) RETURN b"),
    verdict("MATCH (a) WITH a.prop AS prop MATCH (b)<--(prop) RETURN b")
  ] == [
    "ok",
    "ok",
    "SyntaxError:NonConstantExpression",
    "SyntaxError:NonConstantExpression",
    "ok",
    "SyntaxError:VariableTypeConflict"
  ] : List<&2, String>}

def constants_and_stored_values():
  {==}

law expressions_are_typed:
  {[
    verdict("RETURN 123 AND true"),
    verdict("WITH 1 AS x RETURN x.num"),
    verdict("RETURN none(x IN ['a'] WHERE x % 2 = 0) AS r"),
    verdict("MATCH (n) RETURN foo(n)"),
    verdict("MATCH (n) WHERE (n)-[r]->(a) RETURN n"),
    verdict("MATCH (n) WHERE (n)-->() RETURN n")
  ] == [
    "SyntaxError:InvalidArgumentType",
    "TypeError:InvalidArgumentType",
    "SyntaxError:InvalidArgumentType",
    "SyntaxError:UnknownFunction",
    "SyntaxError:UndefinedVariable",
    "ok"
  ] : List<&2, String>}

def expressions_are_typed():
  {==}

law projections_are_checked:
  {[
    verdict("MATCH (me)--(you) RETURN me.age + you.age, me.age + you.age + count(*)"),
    verdict("MATCH (me)--(you) RETURN me.age AS age, count(you.age) AS c ORDER BY me.age + count(you.age)"),
    verdict("MATCH (n) WITH n.a AS foo ORDER BY max(n.b) RETURN foo"),
    verdict("MATCH (a) RETURN DISTINCT a.name ORDER BY a.age"),
    verdict("MATCH (a) WITH a, count(*) RETURN a"),
    verdict("RETURN 1 AS a UNION RETURN 2 AS b"),
    verdict("MATCH (n) RETURN n SKIP -1")
  ] == [
    "SyntaxError:AmbiguousAggregationExpression",
    "ok",
    "SyntaxError:InvalidAggregation",
    "SyntaxError:UndefinedVariable",
    "SyntaxError:NoExpressionAlias",
    "SyntaxError:DifferentColumnsInUnion",
    "SyntaxError:NegativeIntegerArgument"
  ] : List<&2, String>}

def projections_are_checked():
  {==}

law subquery_scopes_are_checked:
  {[
    verdict("MATCH (a), (b) CALL { WITH a RETURN b AS c } RETURN c"),
    verdict("MATCH (a) CALL { WITH a WITH 1 AS b RETURN a AS c } RETURN c"),
    verdict("MATCH (a) CALL { RETURN 1 AS a } RETURN a"),
    verdict("MATCH (a) CALL { WITH a RETURN a.x AS y } RETURN a, y"),
    verdict("MATCH (x) CALL { MATCH (x) RETURN x AS y } RETURN y"),
    verdict("MATCH (a:A WHERE b.x > 1)-->(b) RETURN a"),
    verdict("WITH 1 AS k MATCH (a:A WHERE a.x > k)-->(b) RETURN a"),
    verdict("MATCH (a), (b) RETURN shortestPath((a)-[*]->(b)) AS p")
  ] == [
    "SyntaxError:UndefinedVariable",
    "SyntaxError:UndefinedVariable",
    "SyntaxError:VariableAlreadyBound",
    "ok",
    "ok",
    "SyntaxError:UndefinedVariable",
    "ok",
    "ok"
  ] : List<&2, String>}

def subquery_scopes_are_checked():
  {==}

# Expressions and queries past the step bounds the checks had (4096 parts of
# an expression, 1024 for SKIP and LIMIT, 1024 clauses): an aggregate, a
# variable that is not a grouping key, an undefined variable, a non-constant
# SKIP are found anywhere, and a projected expression is rewritten anywhere.
law checks_long_expressions:
  {[
    SEM.expr_has_aggregate(A.expr_list{zeros(4100n, [A.expr_count_star{}])}),
    SEM.grouping_ok(["x"], A.expr_list{A.expr_count_star{} <> zeros(4100n, [A.expr_variable{"y"}])}),
  ] == [True{}, False{}] : List<&2, Bool>}

def checks_long_expressions():
  {==}

law rewrites_long_expressions:
  {SEM.rewrite_projected(A.expr_list{zeros(4100n, [A.expr_variable{"n"}])}, [SEM.spair{"n", "m"}], True{})
    == A.expr_list{zeros(4100n, [A.expr_variable{"m"}])} : A.CypherExpr}

def rewrites_long_expressions():
  {==}

law checks_long_queries:
  {[
    verdict_ast(A.query_single{Nil{}, Some{projection([ret_item(A.expr_list{zeros(4100n, [A.expr_variable{"nope"}])}, "c")])}}),
    verdict_ast(A.query_single{
      [A.clause_reading{A.clause_unwind{A.expr_list{[A.expr_literal{A.int(1)}]}, "x"}}],
      Some{A.cypher_projection{False{}, [ret_item(A.expr_variable{"x"}, "x")], None{}, Nil{}, Some{A.expr_function{"size", [A.expr_list{zeros(1100n, [A.expr_variable{"x"}])}], False{}}}, None{}}}
    }),
    verdict_ast(A.query_single{
      A.clause_reading{A.clause_with{projection([ret_item(A.expr_literal{A.int(1)}, "a")])}} <> with_a(1100n, [A.clause_reading{A.clause_with{projection([ret_item(A.expr_variable{"a"}, "a"), ret_item(A.expr_variable{"nope"}, "b")])}}]),
      Some{projection([ret_item(A.expr_variable{"a"}, "a")])}
    }),
  ] == [
    "SyntaxError:UndefinedVariable",
    "SyntaxError:NonConstantExpression",
    "SyntaxError:UndefinedVariable",
  ] : List<&2, String>}

def checks_long_queries():
  {==}

# --- Grouping keys of large expressions -------------------------------------------

def grouping_law_zeros(+n: Nat, +tail: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match n:
    case 0n:
      tail
    case 1n+p:
      grouping_law_zeros(p, A.expr_literal{A.int(0)} <> tail)

# [0, ..., 0, name][300].a
def grouping_law_access(+name: String) -> A.CypherExpr:
  A.expr_property{A.expr_index{A.expr_list{grouping_law_zeros(300n, [A.expr_variable{name}])}, A.expr_literal{A.int(300)}}, "a"}

# two accesses that differ only after the 256th part are different keys
# (before, names were cut off there and the second passed as grouped)
law grouping_key_large_expression:
  {[
    SEM.grouping_ok([SEM.expr_name(grouping_law_access("m"))], grouping_law_access("m")),
    SEM.grouping_ok([SEM.expr_name(grouping_law_access("m"))], grouping_law_access("k"))
  ] == [True{}, False{}] : List<&2, Bool>}

def grouping_key_large_expression():
  {==}

# Where the check and its rules (SpecStatic.bend) disagreed, the sources
# decided: a CASE, a list and reduce have the type of all of their values; a
# condition anywhere (a comprehension's or a quantifier's WHERE, a WHEN, an inline
# WHERE) must be able to be true (Pattern1 [11]); a name the evaluator has no
# function for is unknown before anything runs (Return2 [18]); DISTINCT is for
# aggregations; shortestPath takes one pattern; a variable-length relationship's
# inline WHERE reads its name as one relationship.
law rules_decide:
  {[
    verdict("RETURN (CASE WHEN true THEN 1 ELSE true END) AND true"),
    verdict("RETURN [[1], [true]][1][0] AND true"),
    verdict("RETURN reduce(s = true, x IN [] | 1) AND true"),
    verdict("RETURN [x IN [1] WHERE 5 | x]"),
    verdict("RETURN all(x IN [1] WHERE 5)"),
    verdict("RETURN CASE WHEN 1 THEN 2 END"),
    verdict("MATCH (n)-->(m WHERE 5) RETURN n"),
    verdict("RETURN isNaN(1)"),
    verdict("MATCH (n) RETURN size(DISTINCT [n])"),
    verdict("MATCH (n) RETURN shortestPath(n)"),
    verdict("MATCH (n)-[r*1..2 WHERE r.x > 1]->(m) RETURN n"),
    verdict("MATCH (n) RETURN exists((a)-->(m WHERE a.x = m.x))")
  ] == [
    "ok",
    "ok",
    "ok",
    "SyntaxError:InvalidArgumentType",
    "SyntaxError:InvalidArgumentType",
    "SyntaxError:InvalidArgumentType",
    "SyntaxError:InvalidArgumentType",
    "SyntaxError:UnknownFunction",
    "SyntaxError:InvalidAggregation",
    "SyntaxError:UnexpectedSyntax",
    "ok",
    "SyntaxError:UndefinedVariable"
  ] : List<&2, String>}

def rules_decide():
  {==}
