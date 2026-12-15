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
                  R.eval_bind(
                    A,
                    A,
                    transform(query, current),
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
