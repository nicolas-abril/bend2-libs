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
        A.cypher_map_entry{"age", A.cypher_integer{30}},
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
  ]

def sample_relationships() -> List<&2, A.CypherRelationshipValue>:
  [
    A.cypher_relationship_value{
      "r1",
      "KNOWS",
      "a",
      "b",
      [A.cypher_map_entry{"since", A.cypher_integer{2020}}],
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
  [R.cypher_binding{"minAge", A.cypher_integer{18}}]

law fixture_has_three_nodes:
  {R.runtime_list_length(A.CypherNodeValue, sample_nodes()) == 3 : U32}

def fixture_has_three_nodes():
  {==}

law fixture_has_two_relationships:
  {R.runtime_list_length(A.CypherRelationshipValue, sample_relationships()) == 2 : U32}

def fixture_has_two_relationships():
  {==}

law fixture_relationship_endpoints_are_valid:
  {Bool.and(
    Maybe.is_some(&2, A.CypherNodeValue, R.node_get_by_id("a", sample_database())),
    Maybe.is_some(&2, A.CypherNodeValue, R.node_get_by_id("b", sample_database()))
  ) == True{} : Bool}

def fixture_relationship_endpoints_are_valid():
  {==}
