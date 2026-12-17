import Base
import ./Ast.bend as A
import ./Runtime.bend as R

# Shared immutable graph fixture for evaluator and end-to-end conformance laws.

def sample_nodes() -> List<&2, A.CypherNodeValue>:
  [
    A.cypher_node_value{
      "a",
      ["Person"],
      [
        A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
        A.cypher_map_entry{"age", A.int(30)},
      ],
    },
    A.cypher_node_value{
      "b",
      ["Person"],
      [
        A.cypher_map_entry{"name", A.cypher_string{"Bob"}},
        A.cypher_map_entry{"age", A.int(25)},
      ],
    },
    A.cypher_node_value{
      "c",
      ["Company"],
      [A.cypher_map_entry{"name", A.cypher_string{"HOC"}}],
    },
  ]

def sample_relationships() -> List<&2, A.CypherRelationshipValue>:
  [
    A.cypher_relationship_value{
      "r1",
      "KNOWS",
      "a",
      "b",
      [A.cypher_map_entry{"since", A.int(2020)}],
    },
    A.cypher_relationship_value{
      "r2",
      "WORKS_AT",
      "b",
      "c",
      Nil{},
    },
  ]

def sample_database() -> R.CypherDatabase:
  R.cypher_database{sample_nodes(), sample_relationships()}

def sample_parameters() -> List<&2, R.CypherBinding>:
  [R.cypher_binding{"minAge", A.int(18)}]
