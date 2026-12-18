# The tests a pattern makes, for SpecLaws.match_right's hypothesis Decided.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./PatternEval.bend as PE
import ./Outcome.bend as O
import ./Formal.bend as F
import ./SpecBase.bend as B

# The tests a pattern makes of a node n or a relationship rel: x.k = e for each
# entry k: e of its property map (Spec.Props) and its inline WHERE
# (Spec.Holds), as the matcher makes them: a relationship's are read with its
# name bound to it (Spec.one_rel).

def node_tests(chi: A.CypherNodePattern, +n: A.CypherNodeValue) -> List<&2, PE.CypherPatternCheck>:
  match chi:
    case A.cypher_node_pattern{_, _, props, w}:
      PE.entity_checks(None{}, A.cypher_node{n}, props, w)

def rel_tests(rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue) -> List<&2, PE.CypherPatternCheck>:
  match rho:
    case A.cypher_relationship_pattern{_, name, _, _, props, w}:
      PE.entity_checks(PE.relationship_over(name, rel), A.cypher_relationship{rel}, props, w)

# chi is a node pattern of the items, rho a relationship pattern
def NodeIs(+chi: A.CypherNodePattern, item: PE.CypherMatchItem) -> Data:
  match item:
    case PE.item_node{c}:
      {chi == c : A.CypherNodePattern}
    case PE.item_relationship{_, c}:
      {chi == c : A.CypherNodePattern}
    case PE.item_walk{_, c}:
      {chi == c : A.CypherNodePattern}
    case PE.item_end{_}:
      Empty

def NodeOf(+chi: A.CypherNodePattern, items: List<&2, PE.CypherMatchItem>) -> Data:
  match items:
    case Nil{}:
      Empty
    case item <> rest:
      B.Alt<NodeIs(chi, item), NodeOf(chi, rest)>

def RelIs(+rho: A.CypherRelationshipPattern, item: PE.CypherMatchItem) -> Data:
  match item:
    case PE.item_relationship{r, _}:
      {rho == r : A.CypherRelationshipPattern}
    case PE.item_walk{r, _}:
      {rho == r : A.CypherRelationshipPattern}
    case _:
      Empty

def RelOf(+rho: A.CypherRelationshipPattern, items: List<&2, PE.CypherMatchItem>) -> Data:
  match items:
    case Nil{}:
      Empty
    case item <> rest:
      B.Alt<RelIs(rho, item), RelOf(rho, rest)>

# c is a test of a node or a relationship pattern of the items
type Tested<-c: PE.CypherPatternCheck, -items: List<&2, PE.CypherMatchItem>> is Data:
  node_test{chi: A.CypherNodePattern, n: A.CypherNodeValue, of: NodeOf(chi, items), at: B.DIn(PE.CypherPatternCheck, c, node_tests(chi, n))}
  rel_test{rho: A.CypherRelationshipPattern, rel: A.CypherRelationshipValue, of: RelOf(rho, items), at: B.DIn(PE.CypherPatternCheck, c, rel_tests(rho, rel))}

# what a test's expression means, in the row r
def test_meaning(c: PE.CypherPatternCheck, db: R.CypherDatabase, r: S.Row(), p: S.Row()) -> O.Outcome:
  match c:
    case PE.pattern_check{over, e}:
      F.meaning_here(e, db, PE.check_row(over, r), p)

# every test of the pattern (its items, PatternEval.pattern_items), of any node
# and any relationship, has a meaning in every row: none of the cases
# Formal.bend leaves undefined (so no test calls rand()). Where a test's meaning
# is undefined, the semantics does not say whether a row passes it.
def Decided(its: List<&2, PE.CypherMatchItem>, db: R.CypherDatabase, p: S.Row()) -> Type:
  @c: PE.CypherPatternCheck -> Tested<c, its> -> @r: S.Row() -> {O.is_defined(test_meaning(c, db, r, p)) == True{} : Bool}

