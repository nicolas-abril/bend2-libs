# The evaluator against Spec.bend. Each law is open until its proof is in a
# Spec*Proof.bend file; nothing here is claimed before that.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./PatternEval.bend as PE
import ./PatternExprEval.bend as PX
import ./Formal.bend as F

# --- What the laws assume of a graph and a row ---------------------------------------

def nodes_ids(nodes: List<&2, A.CypherNodeValue>) -> List<&2, String>:
  match nodes:
    case Nil{}:
      Nil{}
    case n <> rest:
      S.node_id(n) <> nodes_ids(rest)

def rels_ids(rels: List<&2, A.CypherRelationshipValue>) -> List<&2, String>:
  match rels:
    case Nil{}:
      Nil{}
    case r <> rest:
      S.rel_id(r) <> rels_ids(rest)

def ends_in(rels: List<&2, A.CypherRelationshipValue>, +nodes: List<&2, String>) -> Bool:
  match rels:
    case Nil{}:
      True{}
    case +r <> rest:
      Bool.and(Bool.and(S.has_label(S.rel_from(r), nodes), S.has_label(S.rel_to(r), nodes)), ends_in(rest, nodes))

# a graph: no id twice among nodes, nor among relationships, and every
# relationship's ends are nodes of it
def graph_ok(+db: R.CypherDatabase) -> Bool:
  +ns = nodes_ids(S.nodes_of(db))
  Bool.and(Bool.and(S.distinct(ns), S.distinct(rels_ids(S.rels_of(db)))), ends_in(S.rels_of(db), ns))

# every node and relationship in a value, or in the lists and paths it is made
# of, is the graph's, as the graph has it now
def ValueOk(+db: R.CypherDatabase, v: A.CypherValue) -> Type:
  match v:
    case A.cypher_node{n}:
      S.In(A.CypherNodeValue, n, S.nodes_of(db))
    case A.cypher_relationship{r}:
      S.In(A.CypherRelationshipValue, r, S.rels_of(db))
    case A.cypher_list{x <> rest}:
      ValueOk(db, x) & ValueOk(db, A.cypher_list{rest})
    case A.cypher_path{x <> rest}:
      ValueOk(db, x) & ValueOk(db, A.cypher_path{rest})
    case _:
      Unit

def RowOk(+db: R.CypherDatabase, u: S.Row()) -> Type:
  match u:
    case Nil{}:
      Unit
    case R.cypher_binding{_, v} <> rest:
      ValueOk(db, v) & RowOk(db, rest)

# --- MATCH ------------------------------------------------------------------------

# the matcher's rows are the pattern's matches: every one, once each
law match_right:
  for parts: List<&2, A.CypherPatternPart>
  for db: R.CypherDatabase
  for p: S.Row()
  for u: S.Row()
  for out: List<&2, List<&2, R.CypherBinding>>
  for hg: {graph_ok(db) == True{} : Bool}
  for hu: RowOk(db, u)
  for h: {PE.match_pattern(A.cypher_pattern{parts}, db, u, p) == R.eval_ok{out} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}
  S.Matches<parts, db, p, u, out>

# --- Expressions --------------------------------------------------------------------

# The semantics leaves out no value the evaluator returns. With
# FormalPatternLaws.value_sound (every value it defines is the evaluator's),
# the two are the same function.
law value_complete:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: S.Row()
  for p: S.Row()
  for v: A.CypherValue
  for h: {PX.eval_expression(e, db, u, p) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}
  {F.value(e, db, u, p) == Some{v} : Maybe<&2, A.CypherValue>}
