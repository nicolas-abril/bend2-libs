import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Integer.bend as I
import ./ProcedureEval.bend as PE

# The laws of ProcedureEval.bend.

def eval_default_procedure_call(
  call: A.CypherProcedureCall,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, PE.CypherProcedure>,
  fuel: Nat
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  PE.eval_procedure_call(~PE.default_custom_run, call, rows, db, params, procedures, fuel)

# --- Laws --------------------------------------------------------------------

def sample_label_database() -> R.CypherDatabase:
  R.cypher_database{
    [
      A.cypher_node_value{"a", ["Person"], Nil{}},
      A.cypher_node_value{"b", ["Person", "Company"], Nil{}},
    ],
    Nil{},
  }

def sample_procedure() -> PE.CypherProcedure:
  PE.cypher_procedure{Some{"test"}, "echo", PE.procedure_kind_custom{}, ["value"]}

def sample_procedure_run(
  procedure: PE.CypherProcedure,
  args: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match args:
    case Nil{}:
      R.eval_ok{Nil{}}
    case value <> _:
      R.eval_ok{[[R.cypher_binding{"value", value}]]}

def eval_sample_procedure_call(
  call: A.CypherProcedureCall,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, PE.CypherProcedure>,
  fuel: Nat
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  PE.eval_procedure_call(~sample_procedure_run, call, rows, db, params, procedures, fuel)

law procedure_yield_alias:
  {eval_sample_procedure_call(
    A.cypher_procedure_call{
      Some{"test"},
      "echo",
      [A.expr_literal{A.int(7)}],
      [A.cypher_yield_item{"value", Some{"answer"}}],
      None{},
    },
    [Nil{}],
    R.empty_database(),
    Nil{},
    [sample_procedure()],
    256n
  ) == R.eval_ok{[[R.cypher_binding{"answer", A.int(7)}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def procedure_yield_alias():
  {==}

law procedure_where_filters_output:
  {eval_sample_procedure_call(
    A.cypher_procedure_call{
      Some{"test"},
      "echo",
      [A.expr_literal{A.int(7)}],
      Nil{},
      Some{A.expr_binary{A.binary_gt{}, A.expr_variable{"value"}, A.expr_literal{A.int(10)}}},
    },
    [Nil{}],
    R.empty_database(),
    Nil{},
    [sample_procedure()],
    256n
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def procedure_where_filters_output():
  {==}

def sample_table_procedure() -> PE.CypherProcedure:
  PE.cypher_procedure{
    Some{"test"},
    "table",
    PE.procedure_kind_table{
      ["in"],
      ["INTEGER"],
      ["out"],
      ["INTEGER"],
      [
        [
          A.cypher_map_entry{"in", A.int(1)},
          A.cypher_map_entry{"out", A.int(2)},
        ],
      ],
    },
    ["out"],
  }

law table_procedure_filters_inputs:
  {eval_default_procedure_call(
    A.cypher_procedure_call{
      Some{"test"},
      "table",
      [A.expr_literal{A.int(1)}],
      Nil{},
      None{},
    },
    [Nil{}],
    R.empty_database(),
    Nil{},
    [sample_table_procedure()],
    256n
  ) == R.eval_ok{[[R.cypher_binding{"out", A.int(2)}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def table_procedure_filters_inputs():
  {==}

law unknown_procedure_is_error:
  {eval_default_procedure_call(
    A.cypher_procedure_call{None{}, "missing", Nil{}, Nil{}, None{}},
    [Nil{}],
    R.empty_database(),
    Nil{},
    Nil{},
    256n
  ) == R.eval_error{R.runtime_procedure_error{"missing"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def unknown_procedure_is_error():
  {==}

law builtin_labels_are_distinct:
  {eval_default_procedure_call(
    A.cypher_procedure_call{Some{"db"}, "labels", Nil{}, Nil{}, None{}},
    [Nil{}],
    sample_label_database(),
    Nil{},
    PE.builtin_procedures(),
    256n
  ) == R.eval_ok{
    [
      [R.cypher_binding{"label", A.cypher_string{"Person"}}],
      [R.cypher_binding{"label", A.cypher_string{"Company"}}],
    ]
  } : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def builtin_labels_are_distinct():
  {==}
