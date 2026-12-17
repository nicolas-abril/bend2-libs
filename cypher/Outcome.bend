# What the semantics of expressions (Formal.bend) says of an expression in a
# row: its value, the runtime error it is, or nothing.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R

type Outcome is Data:
  gives{value: A.CypherValue}
  # a runtime error of this category, by the TCK's names ("TypeError",
  # "ArithmeticError", ...). Its message is not specified
  fails{category: String}
  # no source says what the answer is (Formal.bend lists the cases)
  undefined{}

# f of the value
def on(o: Outcome, f: A.CypherValue -> Outcome) -> Outcome:
  match o:
    case gives{v}:
      f(v)
    case fails{category}:
      fails{category}
    case undefined{}:
      undefined{}

def type_error() -> Outcome:
  fails{"TypeError"}

# an evaluation's answer, as an outcome
def told(answer: R.CypherEval<A.CypherValue>) -> Outcome:
  match answer:
    case R.eval_ok{v}:
      gives{v}
    case R.eval_error{error}:
      fails{R.error_category(error)}

# an answer is right when it is the value, or an error of the category, that
# the semantics gives; where it gives nothing, every answer is
def Right(meaning: Outcome, answer: R.CypherEval<A.CypherValue>) -> Type:
  match meaning:
    case gives{v}:
      {answer == R.eval_ok{v} : R.CypherEval<A.CypherValue>}
    case fails{category}:
      {told(answer) == fails{category} : Outcome}
    case undefined{}:
      Unit

# the value, where there is one
def value_of(o: Outcome) -> Maybe<&2, A.CypherValue>:
  match o:
    case gives{v}:
      Some{v}
    case _:
      None{}

def is_defined(o: Outcome) -> Bool:
  match o:
    case undefined{}:
      False{}
    case _:
      True{}
