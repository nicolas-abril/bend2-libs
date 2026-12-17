import Base
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Tokens.bend as T
import ./Ast.bend as A

# The laws of Ast.bend.

def sample_script() -> A.CypherScript:
  A.cypher_script{
    [
      A.statement_query{A.sample_query()},
      A.statement_begin{},
      A.statement_commit{},
    ],
  }

# --- AST sanity laws ---------------------------------------------------------

law sample_query_is_single:
  {A.sample_query() == A.query_single{
    [A.clause_reading{A.clause_match{False{}, A.sample_pattern(), Some{A.sample_predicate()}}}],
    Some{A.sample_return_projection()},
  } : A.CypherQuery}

def sample_query_is_single():
  {==}

law sample_script_is_inhabited:
  {sample_script() == A.cypher_script{
    [A.statement_query{A.sample_query()}, A.statement_begin{}, A.statement_commit{}]
  } : A.CypherScript}

def sample_script_is_inhabited():
  {==}
