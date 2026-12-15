import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./QueryEval.bend as Q
import ./ProjectionEval.bend as P
import ./Show.bend as S
import ./ResultShow.bend as RS

# The laws of ResultShow.bend.

# --- Laws --------------------------------------------------------------------

law shows_empty_query_result:
  {RS.show_query_result(Q.cypher_query_result{
    R.empty_database(),
    Nil{},
    Nil{},
  }) == "\n" : String}

def shows_empty_query_result():
  {==}

law shows_query_rows:
  {RS.show_query_result(Q.cypher_query_result{
    R.empty_database(),
    ["x"],
    [P.cypher_projected_row{Nil{}, [Nil{}], [A.int(1)]}],
  }) == "x\n[1]" : String}

def shows_query_rows():
  {==}
