import Base
import ./Ast.bend as A
import ./QueryParser.bend as Q
import ./UpdateParser.bend as U
import ./ScriptParser.bend as S
import ./Parser.bend as P

# Cross-layer parser conformance corpus.

def query_is_valid(text: String) -> Bool:
  Maybe.is_some(&2, A.CypherQuery, P.parsed_value(A.CypherQuery, Q.parse_query_text(text)))

def update_is_valid(text: String) -> Bool:
  Maybe.is_some(&2, A.CypherUpdatingClause, P.parsed_value(A.CypherUpdatingClause, U.parse_update_clause_text(text)))

def script_is_valid(text: String) -> Bool:
  Maybe.is_some(&2, A.CypherScript, S.parsed_script_value(S.parse_script_text(text)))

law conformance_variable_length_query:
  {query_is_valid(
    "MATCH (a)-[*1..5]->(b) WHERE a.name STARTS WITH 'A' RETURN DISTINCT a ORDER BY a.name DESC SKIP 1 LIMIT 2"
  ) == True{} : Bool}

def conformance_variable_length_query():
  {==}

law conformance_unwind_comprehension:
  {query_is_valid(
    "UNWIND [x IN xs WHERE x > 0 | x * 2] AS x WITH x, count(*) AS n WHERE n > 0 RETURN x"
  ) == True{} : Bool}

def conformance_unwind_comprehension():
  {==}

law conformance_create_set_delete:
  {query_is_valid(
    "MATCH (a) CREATE (b:Person {name: a.name})-[:KNOWS]->(a) SET b.age = 1 REMOVE b.tmp DELETE a"
  ) == True{} : Bool}

def conformance_create_set_delete():
  {==}

law conformance_merge_actions:
  {query_is_valid(
    "MATCH (a) MERGE (a)-[r:KNOWS]->(b) ON CREATE SET r.since = 2020 ON MATCH SET r.active = true RETURN r"
  ) == True{} : Bool}

def conformance_merge_actions():
  {==}

law conformance_foreach:
  {query_is_valid(
    "MATCH (a) FOREACH (x IN [1, 2] | SET a.score = x REMOVE a.tmp) RETURN a"
  ) == True{} : Bool}

def conformance_foreach():
  {==}

law conformance_procedure_yield:
  {query_is_valid(
    "CALL db.labels() YIELD label WHERE label <> '' RETURN label"
  ) == True{} : Bool}

def conformance_procedure_yield():
  {==}

law conformance_union:
  {query_is_valid(
    "MATCH (a:Person) RETURN a UNION ALL MATCH (b:Company) RETURN b"
  ) == True{} : Bool}

def conformance_union():
  {==}

law conformance_cypher_prefix:
  {query_is_valid("CYPHER RETURN 1") == True{} : Bool}

def conformance_cypher_prefix():
  {==}

law conformance_transaction_script:
  {script_is_valid(
    "BEGIN TRANSACTION; CREATE (:Person {name: 'Ada'}); COMMIT;"
  ) == True{} : Bool}

def conformance_transaction_script():
  {==}

law conformance_dynamic_label_update:
  {update_is_valid("SET n:Person += $labels") == True{} : Bool}

def conformance_dynamic_label_update():
  {==}

law conformance_extended_return:
  {query_is_valid(
    "RETURN all(x IN [1, 2] WHERE x > 0), DATE '2026-11-27', b'Hi'"
  ) == True{} : Bool}

def conformance_extended_return():
  {==}

law conformance_pattern_expressions:
  {query_is_valid(
    "RETURN EXISTS ((a)-[:R]->(b)), [(a)-[:R]->(b) | a]"
  ) == True{} : Bool}

def conformance_pattern_expressions():
  {==}

law rejects_invalid_variable_length_range:
  {query_is_valid("MATCH (a)-[*x]->(b) RETURN a") == False{} : Bool}

def rejects_invalid_variable_length_range():
  {==}

law rejects_incomplete_update:
  {update_is_valid("SET n:Person +=") == False{} : Bool}

def rejects_incomplete_update():
  {==}

law rejects_incomplete_procedure:
  {query_is_valid("CALL foo( YIELD") == False{} : Bool}

def rejects_incomplete_procedure():
  {==}
