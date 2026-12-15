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
