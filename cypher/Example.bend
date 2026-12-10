import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Api.bend as Cypher
import ./ResultShow.bend as RS

# Runnable user-flow example: build a graph, run Cypher, render the table.

def example_database() -> R.CypherDatabase:
  R.cypher_database{
    [
      A.cypher_node_value{
        "a",
        ["Person"],
        [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}],
      },
      A.cypher_node_value{
        "b",
        ["Person"],
        [A.cypher_map_entry{"name", A.cypher_string{"Bob"}}],
      },
    ],
    [
      A.cypher_relationship_value{
        "r1",
        "KNOWS",
        "a",
        "b",
        [A.cypher_map_entry{"since", A.cypher_integer{2020}}],
      },
    ],
  }

def main() -> String:
  RS.show_eval_result(Cypher.run_query(
    "MATCH (a:Person)-[:KNOWS]->(b:Person) RETURN a.name AS src, b.name AS dst",
    example_database(),
    Nil{}
  ))
