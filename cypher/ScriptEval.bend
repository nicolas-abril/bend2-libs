import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E

# Transactional script interpretation over an immutable query-state transformer.

type CypherScriptState<A: Data> is Data:
  cypher_script_state{
    current: A,
    snapshots: List<&2, A>,
  }

def eval_script_go(
  ~A: Data,
  ~transform: A.CypherQuery -> A -> R.CypherEval<A>,
  statements: List<&2, A.CypherStatement>,
  +state: CypherScriptState<A>
) -> R.CypherEval<A>:
  match statements state:
    case Nil{} cypher_script_state{current, _}:
      R.eval_ok{current}
    case A.statement_query{query} <> rest cypher_script_state{current, snapshots}:
      R.eval_bind(A, A, transform(query, current), value => eval_script_go(~A, ~transform, rest, cypher_script_state{value, snapshots}))
    case A.statement_begin{} <> rest cypher_script_state{+current, snapshots}:
      eval_script_go(~A, ~transform, rest, cypher_script_state{current, current <> snapshots})
    case A.statement_commit{} <> _ cypher_script_state{_, Nil{}}:
      R.eval_error{R.runtime_transaction_error{"COMMIT without BEGIN"}}
    case A.statement_commit{} <> rest cypher_script_state{current, _ <> remaining}:
      eval_script_go(~A, ~transform, rest, cypher_script_state{current, remaining})
    case A.statement_rollback{} <> _ cypher_script_state{_, Nil{}}:
      R.eval_error{R.runtime_transaction_error{"ROLLBACK without BEGIN"}}
    case A.statement_rollback{} <> rest cypher_script_state{_, snapshot <> remaining}:
      eval_script_go(~A, ~transform, rest, cypher_script_state{snapshot, remaining})

def script_statements(script: A.CypherScript) -> List<&2, A.CypherStatement>:
  match script:
    case A.cypher_script{statements}:
      statements

def eval_script(
  ~A: Data,
  ~transform: A.CypherQuery -> A -> R.CypherEval<A>,
  initial: A,
  script: A.CypherScript
) -> R.CypherEval<A>:
  eval_script_go(
    ~A,
    ~transform,
    script_statements(script),
    cypher_script_state{initial, Nil{}}
  )
