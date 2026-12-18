# The proofs of SpecLaws.bend's laws about expressions, from FormalProof.bend.
# (SpecLaws' other laws stay open here.)
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternExprEval.bend as PX
import ./Outcome.bend as O
import ./Formal.bend as F
import ./FormalProof.bend as FP
import ./SpecLaws.bend as SL

def value_complete_proof(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +v: A.CypherValue, d: {O.is_defined(F.meaning_here(e, db, u, p)) == True{} : Bool}, h: {PX.eval_expression(e, db, u, p) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}) -> {F.value(e, db, u, p) == Some{v} : Maybe<&2, A.CypherValue>}:
  %FP.complete_proof(e, db, u, p, d) : {O.value_of(_) == Some{v} : Maybe<&2, A.CypherValue>}
  %Equal.sym(R.CypherEval<A.CypherValue>, PX.eval_expression(e, db, u, p), R.eval_ok{v}, h) : {O.value_of(O.told(_)) == Some{v} : Maybe<&2, A.CypherValue>}
  {==}

def error_complete_proof(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +error: R.CypherRuntimeError, d: {O.is_defined(F.meaning_here(e, db, u, p)) == True{} : Bool}, h: {PX.eval_expression(e, db, u, p) == R.eval_error{error} : R.CypherEval<A.CypherValue>}) -> {F.meaning_here(e, db, u, p) == O.fails{R.error_category(error)} : O.Outcome}:
  %FP.complete_proof(e, db, u, p, d) : {_ == O.fails{R.error_category(error)} : O.Outcome}
  %Equal.sym(R.CypherEval<A.CypherValue>, PX.eval_expression(e, db, u, p), R.eval_error{error}, h) : {O.told(_) == O.fails{R.error_category(error)} : O.Outcome}
  {==}

def error_sound_proof(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +c: String, h: {F.meaning_here(e, db, u, p) == O.fails{c} : O.Outcome}) -> {O.told(PX.eval_expression(e, db, u, p)) == O.fails{c} : O.Outcome}:
  %h : O.Right(_, PX.eval_expression(e, db, u, p))
  FP.here(e, db, u, p)

def SL.value_complete(e, db, u, p, v, d, h):
  value_complete_proof(e, db, u, p, v, d, h)

def SL.error_complete(e, db, u, p, error, d, h):
  error_complete_proof(e, db, u, p, error, d, h)

def SL.error_sound(e, db, u, p, c, h):
  error_sound_proof(e, db, u, p, c, h)
