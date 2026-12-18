import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Parser.bend as P
import ./QueryParser.bend as QP
import ./QueryEval.bend as QE
import ./ProcedureEval.bend as PE
import ./ProjectionEval.bend as PRJ
import ./ScriptParser.bend as SP
import ./ScriptEval.bend as SE
import ./Semantic.bend as SEM
import ./Api.bend as Cypher
import ./ResultShow.bend as RS

# The laws of Api.bend.

# --- Laws --------------------------------------------------------------------

law api_runs_query:
  {Cypher.run_query("RETURN 1 + 2 AS value", R.empty_database(), Nil{}) == R.eval_ok{
    QE.cypher_query_result{
      R.empty_database(),
      ["value"],
      [
        PRJ.cypher_projected_row{
          [R.cypher_binding{"value", A.int(3)}],
          [Nil{}],
          [A.int(3)],
        },
      ],
    }
  } : R.CypherEval<QE.CypherQueryResult>}

def api_runs_query():
  {==}

law api_reports_parse_error:
  {Cypher.run_query("MATCH", R.empty_database(), Nil{}) == R.eval_error{
    R.runtime_parse_error{"expected symbol", 5}
  } : R.CypherEval<QE.CypherQueryResult>}

def api_reports_parse_error():
  {==}

# A key written twice: a map literal, CREATE and SET keep the last one, where
# it is written; MATCH requires each (as Neo4j does).

law api_map_literal_keeps_last_key:
  {RS.show_eval_result(Cypher.run_query("RETURN {a: 1, b: 2, a: 3} AS m, {a: 1, a: 2}.a AS v, keys({a: 1, b: 2, a: 3}) AS k", R.empty_database(), Nil{})) == "m | v | k\n[{b: 2, a: 3}, 2, ['b', 'a']]" : String}

def api_map_literal_keeps_last_key():
  {==}

law api_create_keeps_last_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (x:Q {a: 1, a: 2}) RETURN x.a AS v, keys(x) AS k", R.empty_database(), Nil{})) == "v | k\n[2, ['a']]" : String}

def api_create_keeps_last_key():
  {==}

law api_set_keeps_last_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (:B {id: 1}) WITH 1 AS one MATCH (b:B) SET b += {k: 1, k: 5} RETURN b.k AS k", R.empty_database(), Nil{})) == "k\n[5]" : String}

def api_set_keeps_last_key():
  {==}

law api_match_requires_every_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (:B {id: 1}), (:B {id: 2}) WITH 1 AS one MATCH (b:B {id: 1, id: 2}) RETURN count(b) AS c", R.empty_database(), Nil{})) == "c\n[0]" : String}

def api_match_requires_every_key():
  {==}

law api_match_repeated_equal_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (:B {id: 1}), (:B {id: 2}) WITH 1 AS one MATCH (b:B {id: 2, id: 2}) RETURN b.id AS i", R.empty_database(), Nil{})) == "i\n[2]" : String}

def api_match_repeated_equal_key():
  {==}

# A pattern in the WHERE of a list comprehension or a quantifier is a test,
# as in any WHERE: openCypher's grammar makes a pattern a boolean primary and
# every WHERE the same <value expression>; Neo4j 5 allows a pattern only
# there, as an existence check.

law api_list_comprehension_where_pattern_is_a_test:
  {RS.show_eval_result(Cypher.run_query("CREATE (a:P {name: 'Ada'}), (b:P {name: 'Bob'}), (c:P {name: 'Cy'}), (a)-[:K]->(b), (b)-[:K]->(a), (a)-[:K]->(c) WITH 1 AS one MATCH (n:P) WITH n ORDER BY n.name RETURN n.name AS n, [x IN [n] WHERE (x)-->() | x.name] AS out", R.empty_database(), Nil{})) == "n | out\n['Ada', ['Ada']]\n['Bob', ['Bob']]\n['Cy', []]" : String}

def api_list_comprehension_where_pattern_is_a_test():
  {==}

law api_quantifier_where_pattern_is_a_test:
  {RS.show_eval_result(Cypher.run_query("CREATE (a:P {name: 'Ada'}), (b:P {name: 'Bob'}), (c:P {name: 'Cy'}), (a)-[:K]->(b), (b)-[:K]->(a), (a)-[:K]->(c) WITH 1 AS one MATCH (n:P) WITH n ORDER BY n.name RETURN n.name AS n, any(x IN [n] WHERE (x)-->()) AS a, all(x IN [n] WHERE NOT (x)-->()) AS b", R.empty_database(), Nil{})) == "n | a | b\n['Ada', true, false]\n['Bob', true, false]\n['Cy', false, true]" : String}

def api_quantifier_where_pattern_is_a_test():
  {==}

law api_quantifier_where_patterns_combine:
  {RS.show_eval_result(Cypher.run_query("CREATE (a:P {name: 'Ada'}), (b:P {name: 'Bob'}), (c:P {name: 'Cy'}), (a)-[:K]->(b), (b)-[:K]->(a), (a)-[:K]->(c) WITH 1 AS one MATCH (n:P) WITH n ORDER BY n.name RETURN n.name AS n, none(x IN [n] WHERE (x)<--() AND (x)-->()) AS c, single(x IN [n] WHERE (x)-->() OR x.name = 'Cy') AS s", R.empty_database(), Nil{})) == "n | c | s\n['Ada', false, true]\n['Bob', false, true]\n['Cy', true, true]" : String}

def api_quantifier_where_patterns_combine():
  {==}

# A pattern tested outside a WHERE: an operand of NOT or AND, a CASE's
# condition, inside a reduce. Where its value would be read it is refused.

law api_pattern_is_a_test_wherever_it_is_tested:
  {RS.show_eval_result(Cypher.run_query("CREATE (a:P {name: 'Ada'}), (b:P {name: 'Bob'}), (a)-[:K]->(b) WITH 1 AS one MATCH (n:P) WITH n ORDER BY n.name RETURN n.name AS n, NOT (n)-->() AS a, (n)-->() AND true AS b, CASE WHEN (n)-->() THEN 1 ELSE 0 END AS c, reduce(s = false, x IN [n] | s OR (x)-->()) AS d", R.empty_database(), Nil{})) == "n | a | b | c | d\n['Ada', false, true, 1, true]\n['Bob', true, false, 0, false]" : String}

def api_pattern_is_a_test_wherever_it_is_tested():
  {==}

law api_pattern_has_no_value:
  {[
    Cypher.run_query("MATCH (n) RETURN CASE n WHEN (n)-->() THEN 1 END AS x", R.empty_database(), Nil{}),
    Cypher.run_query("MATCH (n) WHERE (n)-->() = true RETURN n", R.empty_database(), Nil{}),
  ] == [
    R.eval_error{R.runtime_semantic_error{"SyntaxError", "UnexpectedSyntax"}},
    R.eval_error{R.runtime_semantic_error{"SyntaxError", "UnexpectedSyntax"}},
  ] : List<&2, R.CypherEval<QE.CypherQueryResult>>}

def api_pattern_has_no_value():
  {==}

# The WHERE of a WITH comes after its ORDER BY, SKIP and LIMIT, and filters the
# rows they leave, as openCypher's grammar writes it: WITH <return statement
# body> [<order by and page clause>] [<where clause>]. Before them, or after a
# RETURN, it is a syntax error. (For every projection:
# ProjectionEvalLaws.projection_where_filters_last.)

law api_with_where_after_order_by:
  {RS.show_eval_result(Cypher.run_query("CREATE (:P {name: 'Bob'}), (:P {name: 'Ada'}) WITH 1 AS one MATCH (n:P) WITH n ORDER BY n.name WHERE n.name = 'Ada' RETURN n.name", R.empty_database(), Nil{})) == "n.name\n['Ada']" : String}

def api_with_where_after_order_by():
  {==}

law api_with_limit_before_where:
  {RS.show_eval_result(Cypher.run_query("UNWIND [4, 2, 1, 3] AS x WITH x ORDER BY x LIMIT 3 WHERE x > 1 RETURN x", R.empty_database(), Nil{})) == "x\n[2]\n[3]" : String}

def api_with_limit_before_where():
  {==}

# the UNWIND makes three rows only (QueryEval's unwind_cap)
law api_with_limit_before_where_capped:
  {RS.show_eval_result(Cypher.run_query("UNWIND range(1, 1000000000) AS x WITH x SKIP 1 LIMIT 2 WHERE x > 2 RETURN x", R.empty_database(), Nil{})) == "x\n[3]" : String}

def api_with_limit_before_where_capped():
  {==}

# the first of equal rows stays, then the WHERE reads the projected value
law api_with_distinct_before_where:
  {RS.show_eval_result(Cypher.run_query("UNWIND [1, 2, 3, 4] AS x WITH DISTINCT x % 2 AS odd ORDER BY odd DESC LIMIT 1 WHERE x % 2 = 1 RETURN odd", R.empty_database(), Nil{})) == "odd\n[1]" : String}

def api_with_distinct_before_where():
  {==}

law api_where_before_order_by_is_refused:
  {Cypher.run_query("WITH 1 AS x WHERE x > 0 ORDER BY x RETURN x", R.empty_database(), Nil{}) == R.eval_error{R.runtime_parse_error{"expected keyword", 24}} : R.CypherEval<QE.CypherQueryResult>}

def api_where_before_order_by_is_refused():
  {==}

law api_where_after_return_is_refused:
  {Cypher.run_query("WITH 1 AS x RETURN x WHERE x > 0", R.empty_database(), Nil{}) == R.eval_error{R.runtime_parse_error{"unexpected token after query", 21}} : R.CypherEval<QE.CypherQueryResult>}

def api_where_after_return_is_refused():
  {==}

# CREATE's and MERGE's properties and actions read patterns like any other
# expression (QueryEval.update_exprs evaluates them row by row, as SET's).

law api_create_properties_read_patterns:
  {RS.show_eval_result(Cypher.run_query("CREATE (a:P {name: 'Ada'}), (b:P {name: 'Bob'}), (a)-[:K]->(b) WITH 1 AS one MATCH (n:P) WITH n ORDER BY n.name CREATE (m:Q {leaf: NOT (n)-->(), k: size([(n)-->(x) | x])}) RETURN n.name AS n, m.leaf AS leaf, m.k AS k", R.empty_database(), Nil{})) == "n | leaf | k\n['Ada', false, 1]\n['Bob', true, 0]" : String}

def api_create_properties_read_patterns():
  {==}

law api_merge_properties_read_patterns:
  {RS.show_eval_result(Cypher.run_query("CREATE (a:P {name: 'Ada'}), (b:P {name: 'Bob'}), (a)-[:K]->(b) WITH 1 AS one MATCH (n:P) WITH n ORDER BY n.name MERGE (m:Q {name: n.name, out: (n)-->() OR false}) ON CREATE SET m.c = NOT (n)<--() RETURN m.name AS n, m.out AS o, m.c AS c", R.empty_database(), Nil{})) == "n | o | c\n['Ada', true, true]\n['Bob', false, false]" : String}

def api_merge_properties_read_patterns():
  {==}

# UNION (without ALL) keeps one row of each set of equivalent rows, as
# DISTINCT does (CIP2016-06-14): 1 and 1.0 are one row, and so are two nulls
law api_union_rows_by_equivalence:
  {[
    RS.show_eval_result(Cypher.run_query("RETURN 1 AS x UNION RETURN 1.0 AS x", R.empty_database(), Nil{})),
    RS.show_eval_result(Cypher.run_query("RETURN null AS x UNION RETURN null AS x", R.empty_database(), Nil{})),
    RS.show_eval_result(Cypher.run_query("RETURN 1 AS x UNION ALL RETURN 1.0 AS x", R.empty_database(), Nil{})),
  ] == ["x\n[1]", "x\n[null]", "x\n[1]\n[1.0]"] : List<&2, String>}

def api_union_rows_by_equivalence():
  {==}
