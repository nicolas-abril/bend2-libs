import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./ExtendedParser.bend as EP
import ./Parser.bend as P

# Parse-then-evaluate conformance laws for the complete expression layer.

def eval_parse_result(
  result: P.CypherParse<A.CypherExpr>,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match result:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{expr, _}:
      E.eval_default(expr, db, env, params)

def eval_text(
  text: String,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  eval_parse_result(EP.parse_extended_expression_text(text), db, env, params)

law conformance_arithmetic:
  {eval_text("2 + 3 * 4", R.empty_database(), Nil{}, Nil{}) == R.eval_ok{
    A.cypher_integer{14}
  } : R.CypherEval<A.CypherValue>}

def conformance_arithmetic():
  {==}

law conformance_comprehension:
  {eval_text(
    "[x IN [1, 2, 3] WHERE x > 1 | x * 2]",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{
    A.cypher_list{
      [A.cypher_integer{4}, A.cypher_integer{6}]
    }
  } : R.CypherEval<A.CypherValue>}

def conformance_comprehension():
  {==}

law conformance_case:
  {eval_text(
    "CASE WHEN true THEN 'yes' ELSE 'no' END",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_string{"yes"}} : R.CypherEval<A.CypherValue>}

def conformance_case():
  {==}

law conformance_property_and_index:
  {eval_text(
    "m.a + xs[1]",
    R.empty_database(),
    [
      R.cypher_binding{"m", A.cypher_map{[A.cypher_map_entry{"a", A.cypher_integer{5}}]}},
      R.cypher_binding{"xs", A.cypher_list{[A.cypher_integer{1}, A.cypher_integer{2}]}},
    ],
    Nil{}
  ) == R.eval_ok{A.cypher_integer{7}} : R.CypherEval<A.CypherValue>}

def conformance_property_and_index():
  {==}

law conformance_map_string_index:
  {eval_text(
    "m['name']",
    R.empty_database(),
    [R.cypher_binding{"m", A.cypher_map{
      [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]
    }}],
    Nil{}
  ) == R.eval_ok{A.cypher_string{"Ada"}} : R.CypherEval<A.CypherValue>}

def conformance_map_string_index():
  {==}

law conformance_slice:
  {eval_text(
    "xs[1..3]",
    R.empty_database(),
    [R.cypher_binding{"xs", A.cypher_list{
      [
        A.cypher_integer{0},
        A.cypher_integer{1},
        A.cypher_integer{2},
        A.cypher_integer{3},
      ]
    }}],
    Nil{}
  ) == R.eval_ok{A.cypher_list{
    [A.cypher_integer{1}, A.cypher_integer{2}]
  }} : R.CypherEval<A.CypherValue>}

def conformance_slice():
  {==}

law conformance_slice_ast_exclusive:
  {E.eval_default(
    A.expr_slice{
      A.expr_list{
        [
          A.expr_literal{A.cypher_integer{0}},
          A.expr_literal{A.cypher_integer{1}},
          A.expr_literal{A.cypher_integer{2}},
          A.expr_literal{A.cypher_integer{3}},
        ]
      },
      Some{A.expr_literal{A.cypher_integer{1}}},
      Some{A.expr_literal{A.cypher_integer{3}}},
      None{},
    },
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_list{
    [A.cypher_integer{1}, A.cypher_integer{2}]
  }} : R.CypherEval<A.CypherValue>}

def conformance_slice_ast_exclusive():
  {==}

law conformance_all_quantifier:
  {eval_text(
    "all(x IN xs WHERE x > 0)",
    R.empty_database(),
    [R.cypher_binding{"xs", A.cypher_list{
      [A.cypher_integer{1}, A.cypher_integer{2}]
    }}],
    Nil{}
  ) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def conformance_all_quantifier():
  {==}

law conformance_any_quantifier:
  {eval_text(
    "any(x IN xs WHERE x = 2)",
    R.empty_database(),
    [R.cypher_binding{"xs", A.cypher_list{
      [A.cypher_integer{1}, A.cypher_integer{2}]
    }}],
    Nil{}
  ) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def conformance_any_quantifier():
  {==}

law conformance_distinct_count:
  {eval_text(
    "count(DISTINCT [1, 1, 2])",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_integer{2}} : R.CypherEval<A.CypherValue>}

def conformance_distinct_count():
  {==}

law conformance_temporal_literal:
  {eval_text(
    "DATE '2026-11-28'",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_date{A.cypher_ymd{2026, 11, 28}}} : R.CypherEval<A.CypherValue>}

def conformance_temporal_literal():
  {==}

law conformance_bytes_literal:
  {eval_text(
    "b'Hi'",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_bytes{[72, 105]}} : R.CypherEval<A.CypherValue>}

def conformance_bytes_literal():
  {==}

law conformance_unbound_variable:
  {eval_text(
    "missing + 1",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<A.CypherValue>}

def conformance_unbound_variable():
  {==}

law conformance_division_by_zero:
  {eval_text(
    "1 / 0",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_error{R.runtime_division_by_zero{}} : R.CypherEval<A.CypherValue>}

def conformance_division_by_zero():
  {==}

law conformance_parse_error:
  {eval_text(
    "1 +",
    R.empty_database(),
    Nil{},
    Nil{}
  ) == R.eval_error{R.runtime_parse_error{"expected expression", 3}} : R.CypherEval<A.CypherValue>}

def conformance_parse_error():
  {==}
