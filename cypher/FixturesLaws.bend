import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Fixtures.bend as F

# The laws of Fixtures.bend.

law fixture_has_three_nodes:
  {R.runtime_list_length(A.CypherNodeValue, F.sample_nodes()) == 3 : U32}

def fixture_has_three_nodes():
  {==}

law fixture_has_two_relationships:
  {R.runtime_list_length(A.CypherRelationshipValue, F.sample_relationships()) == 2 : U32}

def fixture_has_two_relationships():
  {==}

law fixture_relationship_endpoints_are_valid:
  {Bool.and(
    Maybe.is_some(&2, A.CypherNodeValue, R.node_get_by_id("a", F.sample_database())),
    Maybe.is_some(&2, A.CypherNodeValue, R.node_get_by_id("b", F.sample_database()))
  ) == True{} : Bool}

def fixture_relationship_endpoints_are_valid():
  {==}
