import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./QueryParser.bend as QP
import ./Parser.bend as P
import ./QueryEval.bend as QE
import ./ProcedureEval.bend as PE
import ./Fixtures.bend as F
import ./ResultShow.bend as RS
import ./ScriptParser.bend as SP
import ./ScriptEval.bend as SE

# End-to-end parse + evaluate + deterministic-result conformance laws.

def run_parse_result(
  result: P.CypherParse<A.CypherQuery>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<QE.CypherQueryResult>:
  match result:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{query, _}:
      QE.eval_query_default(query, db, params, PE.builtin_procedures())

def run_query_text(
  text: String,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<QE.CypherQueryResult>:
  run_parse_result(QP.parse_query_text(text), db, params)

def run_fixture(text: String) -> R.CypherEval<QE.CypherQueryResult>:
  run_query_text(text, F.sample_database(), F.sample_parameters())

def run_fixture_db(text: String) -> R.CypherEval<R.CypherDatabase>:
  E.eval_fold(
    QE.CypherQueryResult,
    R.CypherEval<R.CypherDatabase>,
    run_fixture(text),
    error => R.eval_error{error},
    result => R.eval_ok{QE.query_result_db(result)}
  )

def database_node_count(db: R.CypherDatabase) -> U32:
  match db:
    case R.cypher_database{nodes, _}:
      R.runtime_list_length(A.CypherNodeValue, nodes)

def database_relationship_count(db: R.CypherDatabase) -> U32:
  match db:
    case R.cypher_database{_, relationships}:
      R.runtime_list_length(A.CypherRelationshipValue, relationships)

def eval_u32_is(result: R.CypherEval<U32>, expected: U32) -> Bool:
  match result:
    case R.eval_ok{value}:
      U32.is_eq(value, expected)
    case R.eval_error{_}:
      False{}

def run_fixture_node_count(text: String) -> R.CypherEval<U32>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<U32>,
    run_fixture_db(text),
    error => R.eval_error{error},
    db => R.eval_ok{database_node_count(db)}
  )

def run_fixture_relationship_count(text: String) -> R.CypherEval<U32>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<U32>,
    run_fixture_db(text),
    error => R.eval_error{error},
    db => R.eval_ok{database_relationship_count(db)}
  )

law e2e_match_order_alias:
  {RS.show_eval_result(run_fixture(
    "MATCH (a:Person) RETURN a.name AS name ORDER BY name"
  )) == "name\n['Ada']\n['Bob']" : String}

def e2e_match_order_alias():
  {==}

law e2e_relationship_match:
  {RS.show_eval_result(run_fixture(
    "MATCH (a)-[:KNOWS]->(b) RETURN a.name AS src, b.name AS dst"
  )) == "src | dst\n['Ada', 'Bob']" : String}

def e2e_relationship_match():
  {==}

law e2e_where_parameter:
  {RS.show_eval_result(run_fixture(
    "MATCH (a:Person) WHERE a.age > $minAge RETURN a.name AS name"
  )) == "name\n['Ada']\n['Bob']" : String}

def e2e_where_parameter():
  {==}

law e2e_aggregate:
  {RS.show_eval_result(run_fixture(
    "MATCH (a:Person) RETURN count(a) AS total"
  )) == "total\n[2]" : String}

def e2e_aggregate():
  {==}

law e2e_unwind_with_order:
  {RS.show_eval_result(run_fixture(
    "UNWIND [1, 2, 3] AS x WITH x WHERE x > 1 RETURN x * 2 AS value ORDER BY x DESC"
  )) == "value\n[6]\n[4]" : String}

def e2e_unwind_with_order():
  {==}

law e2e_union_all:
  {RS.show_eval_result(run_fixture(
    "MATCH (a:Person) RETURN a.name AS name UNION ALL MATCH (c:Company) RETURN c.name AS name"
  )) == "name\n['Ada']\n['Bob']\n['HOC']" : String}

def e2e_union_all():
  {==}

law e2e_procedure_yield:
  {RS.show_eval_result(run_fixture(
    "CALL db.labels() YIELD label RETURN label"
  )) == "label\n['Person']\n['Company']" : String}

def e2e_procedure_yield():
  {==}

law e2e_optional_match_no_rows:
  {RS.show_eval_result(run_fixture(
    "OPTIONAL MATCH (a:Person {name: 'Nobody'}) RETURN a.name AS name"
  )) == "name\n[null]" : String}

def e2e_optional_match_no_rows():
  {==}

law e2e_set_returns_updated_value:
  {RS.show_eval_result(run_fixture(
    "MATCH (a {name: 'Ada'}) SET a.age = 31 RETURN a.age AS age"
  )) == "age\n[31]" : String}

def e2e_set_returns_updated_value():
  {==}

law e2e_remove_returns_null:
  {RS.show_eval_result(run_fixture(
    "MATCH (a {name: 'Ada'}) REMOVE a.age RETURN a.age AS age"
  )) == "age\n[null]" : String}

def e2e_remove_returns_null():
  {==}

law e2e_set_labels_updates_environment:
  {RS.show_eval_result(run_fixture(
    "MATCH (a {name: 'Ada'}) SET a:Admin RETURN labels(a) AS labels"
  )) == "labels\n[['Person', 'Admin']]" : String}

def e2e_set_labels_updates_environment():
  {==}

law e2e_exists_pattern_expression:
  {RS.show_eval_result(run_fixture(
    "MATCH (a:Person) RETURN EXISTS ((a)-[:KNOWS]->(b)) AS knows"
  )) == "knows\n[true]\n[false]" : String}

def e2e_exists_pattern_expression():
  {==}

law e2e_pattern_comprehension_expression:
  {RS.show_eval_result(run_fixture(
    "MATCH (a:Person) RETURN [(a)-[:KNOWS]->(b) | b.name] AS names"
  )) == "names\n[['Bob']]\n[[]]" : String}

def e2e_pattern_comprehension_expression():
  {==}

law e2e_parse_error_is_total:
  {run_fixture("MATCH") == R.eval_error{
    R.runtime_parse_error{"expected symbol", 5}
  } : R.CypherEval<QE.CypherQueryResult>}

def e2e_parse_error_is_total():
  {==}

def script_query_transform(
  query: A.CypherQuery,
  db: R.CypherDatabase
) -> R.CypherEval<R.CypherDatabase>:
  E.eval_fold(
    QE.CypherQueryResult,
    R.CypherEval<R.CypherDatabase>,
    QE.eval_query_default(query, db, F.sample_parameters(), PE.builtin_procedures()),
    error => R.eval_error{error},
    result => R.eval_ok{QE.query_result_db(result)}
  )

def run_script_parse_result(
  result: P.CypherParse<A.CypherScript>
) -> R.CypherEval<R.CypherDatabase>:
  match result:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{script, _}:
      SE.eval_script(
        ~R.CypherDatabase,
        ~script_query_transform,
        F.sample_database(),
        script,
        4096n
      )

def run_script_text(text: String) -> R.CypherEval<R.CypherDatabase>:
  run_script_parse_result(SP.parse_script_text(text))

law e2e_script_rollback_restores_database:
  {run_script_text(
    "BEGIN; MATCH (a {name: 'Ada'}) SET a.age = 31; ROLLBACK;"
  ) == R.eval_ok{F.sample_database()} : R.CypherEval<R.CypherDatabase>}

def e2e_script_rollback_restores_database():
  {==}

law e2e_script_commit_keeps_database:
  {run_script_text(
    "BEGIN; MATCH (a {name: 'Ada'}) SET a.age = 31; COMMIT;"
  ) == R.eval_ok{
    R.cypher_database{
      [
        A.cypher_node_value{
          "a",
          ["Person"],
          [
            A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
            A.cypher_map_entry{"age", A.cypher_integer{31}},
          ],
        },
        A.cypher_node_value{
          "b",
          ["Person"],
          [
            A.cypher_map_entry{"name", A.cypher_string{"Bob"}},
            A.cypher_map_entry{"age", A.cypher_integer{25}},
          ],
        },
        A.cypher_node_value{
          "c",
          ["Company"],
          [A.cypher_map_entry{"name", A.cypher_string{"HOC"}}],
        },
      ],
      F.sample_relationships(),
    }
  } : R.CypherEval<R.CypherDatabase>}

def e2e_script_commit_keeps_database():
  {==}

law e2e_create_updates_database:
  {RS.show_eval_result(run_fixture(
    "CREATE (:Person {name: 'Cid'})"
  )) == "\n" : String}

def e2e_create_updates_database():
  {==}

law e2e_create_changes_graph_counts:
  {Bool.and(
    eval_u32_is(run_fixture_node_count("CREATE (:Person {name: 'Cid'})"), 4),
    eval_u32_is(run_fixture_relationship_count("CREATE (:Person {name: 'Cid'})"), 2)
  ) == True{} : Bool}

def e2e_create_changes_graph_counts():
  {==}

law e2e_merge_create_changes_graph_counts:
  {Bool.and(
    eval_u32_is(run_fixture_node_count(
      "MATCH (a {name: 'Ada'}) MERGE (a)-[r:KNOWS]->(b {name: 'Cid'}) ON CREATE SET r.since = 2024"
    ), 4),
    eval_u32_is(run_fixture_relationship_count(
      "MATCH (a {name: 'Ada'}) MERGE (a)-[r:KNOWS]->(b {name: 'Cid'}) ON CREATE SET r.since = 2024"
    ), 3)
  ) == True{} : Bool}

def e2e_merge_create_changes_graph_counts():
  {==}

law e2e_create_relationship_pattern:
  {RS.show_eval_result(run_fixture(
    "CREATE (p:Person {name: 'Cid'})-[:KNOWS]->(q:Person {name: 'Dee'})"
  )) == "\n" : String}

def e2e_create_relationship_pattern():
  {==}

law e2e_merge_match_action:
  {RS.show_eval_result(run_fixture(
    "MATCH (a {name: 'Ada'}) MERGE (a)-[r:KNOWS]->(b {name: 'Bob'}) ON CREATE SET r.fresh = true ON MATCH SET r.since = 2021 RETURN r.since AS since"
  )) == "since\n[2021]" : String}

def e2e_merge_match_action():
  {==}

law e2e_merge_create_action:
  {RS.show_eval_result(run_fixture(
    "MATCH (a {name: 'Ada'}) MERGE (a)-[r:KNOWS]->(b {name: 'Cid'}) ON CREATE SET r.since = 2024 RETURN r.since AS since"
  )) == "since\n[2024]" : String}

def e2e_merge_create_action():
  {==}

law e2e_foreach_updates_row:
  {RS.show_eval_result(run_fixture(
    "MATCH (a {name: 'Ada'}) FOREACH (x IN [1, 2] | SET a.score = x) RETURN a.score AS score"
  )) == "score\n[2]" : String}

def e2e_foreach_updates_row():
  {==}

law e2e_detach_delete_changes_graph_counts:
  {Bool.and(
    eval_u32_is(run_fixture_node_count("MATCH (a {name: 'Ada'}) DETACH DELETE a"), 2),
    eval_u32_is(run_fixture_relationship_count("MATCH (a {name: 'Ada'}) DETACH DELETE a"), 1)
  ) == True{} : Bool}

def e2e_detach_delete_changes_graph_counts():
  {==}

law e2e_delete_connected_node_is_error:
  {run_fixture("MATCH (a {name: 'Ada'}) DELETE a") == R.eval_error{
    R.runtime_entity_in_use{"node", "a"}
  } : R.CypherEval<QE.CypherQueryResult>}

def e2e_delete_connected_node_is_error():
  {==}

# MANDATORY MATCH (openCypher 9): like MATCH, but a row without a match fails the query
def e2e_outcome(r: R.CypherEval<QE.CypherQueryResult>) -> String:
  match r:
    case R.eval_ok{_}:
      "ok"
    case R.eval_error{R.runtime_semantic_error{_, detail}}:
      detail
    case R.eval_error{_}:
      "error"

law e2e_mandatory_match_without_match_fails:
  {e2e_outcome(run_fixture("MANDATORY MATCH (n:Missing) RETURN n")) == "MandatoryMatchFailed" : String}

def e2e_mandatory_match_without_match_fails():
  {==}

law e2e_mandatory_match_with_match_is_match:
  {e2e_outcome(run_fixture("MANDATORY MATCH (a {name: 'Ada'}) RETURN a.name AS name")) == "ok" : String}

def e2e_mandatory_match_with_match_is_match():
  {==}

# outside a function's domain the result is null (openCypher 9 reference)
law e2e_math_domain_is_null:
  {RS.show_eval_result(run_fixture("RETURN log(0) AS a, log10(0) AS b, sqrt(-1) AS c, asin(2) AS d, acos(-2) AS e, cot(0) AS f, log(-1) AS g, sqrt(4) AS h")) == "a | b | c | d | e | f | g | h\n[null, null, null, null, null, null, null, 2.0]" : String}

def e2e_math_domain_is_null():
  {==}
