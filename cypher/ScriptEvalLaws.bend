import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./ScriptEval.bend as SE

# The laws of ScriptEval.bend.

# --- Laws --------------------------------------------------------------------

def increment_script_state(
  query: A.CypherQuery,
  state: U32
) -> R.CypherEval<U32>:
  R.eval_ok{U32.add(state, 1)}

law script_rollback_restores_snapshot:
  {SE.eval_script(
    ~U32,
    ~increment_script_state,
    0,
    A.cypher_script{
      [
        A.statement_query{A.sample_query()},
        A.statement_begin{},
        A.statement_query{A.sample_query()},
        A.statement_rollback{},
      ]
    },
    64n
  ) == R.eval_ok{1} : R.CypherEval<U32>}

def script_rollback_restores_snapshot():
  {==}

law script_commit_keeps_changes:
  {SE.eval_script(
    ~U32,
    ~increment_script_state,
    0,
    A.cypher_script{
      [
        A.statement_begin{},
        A.statement_query{A.sample_query()},
        A.statement_commit{},
      ]
    },
    64n
  ) == R.eval_ok{1} : R.CypherEval<U32>}

def script_commit_keeps_changes():
  {==}

law commit_without_begin_is_error:
  {SE.eval_script(
    ~U32,
    ~increment_script_state,
    0,
    A.cypher_script{[A.statement_commit{}]},
    64n
  ) == R.eval_error{R.runtime_transaction_error{"COMMIT without BEGIN"}} : R.CypherEval<U32>}

def commit_without_begin_is_error():
  {==}

law empty_script_preserves_state:
  {SE.eval_script(
    ~U32,
    ~increment_script_state,
    7,
    A.cypher_script{Nil{}},
    64n
  ) == R.eval_ok{7} : R.CypherEval<U32>}

def empty_script_preserves_state():
  {==}
