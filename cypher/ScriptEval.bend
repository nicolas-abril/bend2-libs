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

def consume_script_fuel(
  A: Data,
  fuel: Nat,
  next: Nat -> R.CypherEval<A>
) -> R.CypherEval<A>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      next(next_fuel)

def eval_script_go(
  ~A: Data,
  ~transform: A.CypherQuery -> A -> R.CypherEval<A>,
  statements: List<&2, A.CypherStatement>,
  +state: CypherScriptState<A>,
  +fuel: Nat
) -> R.CypherEval<A>:
  match statements:
    case Nil{}:
      match state:
        case cypher_script_state{current, _}:
          R.eval_ok{current}
    case statement <> rest:
      match statement:
        case A.statement_query{query}:
          match state:
            case cypher_script_state{current, snapshots}:
              consume_script_fuel(
                A,
                fuel,
                next_fuel =>
                  E.eval_fold(
                    A,
                    R.CypherEval<A>,
                    transform(query, current),
                    error => R.eval_error{error},
                    value => eval_script_go(
                      ~A,
                      ~transform,
                      rest,
                      cypher_script_state{value, snapshots},
                      next_fuel
                    )
                  )
              )
        case A.statement_begin{}:
          match state:
            case cypher_script_state{+current, snapshots}:
              consume_script_fuel(
                A,
                fuel,
                next_fuel => eval_script_go(
                  ~A,
                  ~transform,
                  rest,
                  cypher_script_state{current, current <> snapshots},
                  next_fuel
                )
              )
        case A.statement_commit{}:
          match state:
            case cypher_script_state{current, Nil{}}:
              R.eval_error{R.runtime_transaction_error{"COMMIT without BEGIN"}}
            case cypher_script_state{current, _ <> remaining}:
              consume_script_fuel(
                A,
                fuel,
                next_fuel => eval_script_go(
                  ~A,
                  ~transform,
                  rest,
                  cypher_script_state{current, remaining},
                  next_fuel
                )
              )
        case A.statement_rollback{}:
          match state:
            case cypher_script_state{_, Nil{}}:
              R.eval_error{R.runtime_transaction_error{"ROLLBACK without BEGIN"}}
            case cypher_script_state{_, snapshot <> remaining}:
              consume_script_fuel(
                A,
                fuel,
                next_fuel => eval_script_go(
                  ~A,
                  ~transform,
                  rest,
                  cypher_script_state{snapshot, remaining},
                  next_fuel
                )
              )

def script_statements(script: A.CypherScript) -> List<&2, A.CypherStatement>:
  match script:
    case A.cypher_script{statements}:
      statements

def eval_script(
  ~A: Data,
  ~transform: A.CypherQuery -> A -> R.CypherEval<A>,
  initial: A,
  script: A.CypherScript,
  fuel: Nat
) -> R.CypherEval<A>:
  eval_script_go(
    ~A,
    ~transform,
    script_statements(script),
    cypher_script_state{initial, Nil{}},
    fuel
  )

# --- Laws --------------------------------------------------------------------

def increment_script_state(
  query: A.CypherQuery,
  state: U32
) -> R.CypherEval<U32>:
  R.eval_ok{U32.add(state, 1)}

law script_rollback_restores_snapshot:
  {eval_script(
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
  {eval_script(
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
  {eval_script(
    ~U32,
    ~increment_script_state,
    0,
    A.cypher_script{[A.statement_commit{}]},
    64n
  ) == R.eval_error{R.runtime_transaction_error{"COMMIT without BEGIN"}} : R.CypherEval<U32>}

def commit_without_begin_is_error():
  {==}

law empty_script_preserves_state:
  {eval_script(
    ~U32,
    ~increment_script_state,
    7,
    A.cypher_script{Nil{}},
    64n
  ) == R.eval_ok{7} : R.CypherEval<U32>}

def empty_script_preserves_state():
  {==}
