# The static check (Semantic.check_query) decides the rules of SpecValid.bend:
# it accepts a query exactly when the rules make it valid, for every query,
# parameters and procedures. CALL { } subqueries are checked 5 levels deep
# (Semantic.sem_sub_5, as QueryEval runs them), so completeness is for
# queries valid within that nesting; a query nested deeper is refused.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ProcedureEval.bend as PE
import ./Semantic.bend as SEM
import ./SpecValid.bend as SV

# accepted: valid
law check_sound:
  for +q: A.CypherQuery
  for +params: List<&2, R.CypherBinding>
  for +procedures: List<&2, PE.CypherProcedure>
  for b: Bool
  for h: {SEM.check_query(q, params, procedures) == R.eval_ok{b} : R.CypherEval<Bool>}
  SV.ValidWithin(5n, q, SEM.binding_names(params), procedures)

# valid (within the nesting the check reads): accepted
law check_complete:
  for +q: A.CypherQuery
  for +params: List<&2, R.CypherBinding>
  for +procedures: List<&2, PE.CypherProcedure>
  for v: SV.ValidWithin(5n, q, SEM.binding_names(params), procedures)
  {SEM.check_query(q, params, procedures) == R.eval_ok{True{}} : R.CypherEval<Bool>}

# refused: no rule makes it valid within that nesting
law reject_right:
  for +q: A.CypherQuery
  for +params: List<&2, R.CypherBinding>
  for +procedures: List<&2, PE.CypherProcedure>
  for e: R.CypherRuntimeError
  for h: {SEM.check_query(q, params, procedures) == R.eval_error{e} : R.CypherEval<Bool>}
  for v: SV.ValidWithin(5n, q, SEM.binding_names(params), procedures)
  Empty
