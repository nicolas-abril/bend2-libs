import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E

# Pure procedure-call evaluation, YIELD projection, and deterministic built-ins.

type CypherProcedureKind is Data:
  procedure_kind_labels{}
  procedure_kind_relationship_types{}
  procedure_kind_property_keys{}
  procedure_kind_custom{}
  procedure_kind_table{
    input_names: List<&2, String>,
    input_types: List<&2, String>,
    output_names: List<&2, String>,
    output_types: List<&2, String>,
    rows: List<&2, List<&2, A.CypherMapEntry>>,
  }

type CypherProcedure is Data:
  cypher_procedure{
    namespace: Maybe<&2, String>,
    name: String,
    kind: CypherProcedureKind,
    columns: List<&2, String>,
  }

def namespace_eq(
  left: Maybe<&2, String>,
  right: Maybe<&2, String>
) -> Bool:
  match left right:
    case None{} None{}:
      True{}
    case Some{a} Some{b}:
      String.eq(a, b)
    case _ _:
      False{}

def procedure_matches(
  call: A.CypherProcedureCall,
  procedure: CypherProcedure
) -> Bool:
  match call procedure:
    case A.cypher_procedure_call{call_namespace, call_name, _, _, _} cypher_procedure{namespace, name, _, _}:
      Bool.and(String.eq(call_name, name), namespace_eq(call_namespace, namespace))

def procedure_find_go(
  +call: A.CypherProcedureCall,
  procedures: List<&2, CypherProcedure>
) -> Maybe<&2, CypherProcedure>:
  match procedures:
    case Nil{}:
      None{}
    case +procedure <> rest:
      Bool.pick(
        Maybe<&2, CypherProcedure>,
        procedure_matches(call, procedure),
        Some{procedure},
        procedure_find_go(call, rest)
      )

def procedure_find(
  call: A.CypherProcedureCall,
  procedures: List<&2, CypherProcedure>
) -> Maybe<&2, CypherProcedure>:
  procedure_find_go(call, procedures)

def eval_args_go(
  +fuel: Nat,
  expressions: List<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match expressions:
        case Nil{}:
          R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
        case expr <> rest:
          E.eval_fold(
            A.CypherValue,
            R.CypherEval<List<&2, A.CypherValue>>,
            E.eval(expr, db, env, params, next_fuel),
            error => R.eval_error{error},
            value => eval_args_go(next_fuel, rest, db, env, params, value <> acc)
          )

def procedure_output_env_go(
  yields: List<&2, A.CypherYieldItem>,
  +procedure_env: List<&2, R.CypherBinding>,
  +acc: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match yields:
    case Nil{}:
      List.reverse(&2, R.CypherBinding, acc)
    case A.cypher_yield_item{+name, alias} <> rest:
      +value = R.runtime_maybe_fold(
        A.CypherValue,
        A.CypherValue,
        R.env_get(name, procedure_env),
        A.cypher_null{},
        value => value
      )
      +output_name = R.runtime_maybe_fold(String, String, alias, name, output => output)
      procedure_output_env_go(rest, procedure_env, R.env_set(output_name, value, acc))

def yields_all(+yields: List<&2, A.CypherYieldItem>) -> Bool:
  match yields:
    case Nil{}:
      True{}
    case [A.cypher_yield_item{name, _}]:
      String.eq(name, "*")
    case _:
      False{}

def procedure_output_env(
  +yields: List<&2, A.CypherYieldItem>,
  +procedure_env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  Bool.pick(
    List<&2, R.CypherBinding>,
    yields_all(yields),
    procedure_env,
    procedure_output_env_go(yields, procedure_env, Nil{})
  )

def procedure_output_passes(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_bool{True{}}:
      True{}
    case _:
      False{}

def filter_procedure_outputs_go(
  +fuel: Nat,
  outputs: List<&2, List<&2, R.CypherBinding>>,
  +yields: List<&2, A.CypherYieldItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match outputs:
        case Nil{}:
          R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
        case +output <> +rest:
          match where_expr:
            case None{}:
              +env = procedure_output_env(yields, output)
              filter_procedure_outputs_go(next_fuel, rest, yields, where_expr, db, params, env <> acc)
            case Some{expr}:
              +env = procedure_output_env(yields, output)
              E.eval_fold(
                A.CypherValue,
                R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                E.eval(expr, db, env, params, next_fuel),
                error => R.eval_error{error},
                value =>
                  Bool.pick(
                    R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                    procedure_output_passes(value),
                    filter_procedure_outputs_go(next_fuel, rest, yields, where_expr, db, params, env <> acc),
                    filter_procedure_outputs_go(next_fuel, rest, yields, where_expr, db, params, acc)
                  )
              )

def unknown_procedure_error(call: A.CypherProcedureCall) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match call:
    case A.cypher_procedure_call{namespace, name, _, _, _}:
      R.eval_error{R.runtime_procedure_error{name}}

# --- Deterministic built-ins --------------------------------------------------

def collect_labels_go(
  nodes: List<&2, A.CypherNodeValue>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match nodes:
    case Nil{}:
      List.reverse(&2, String, acc)
    case A.cypher_node_value{_, labels, _} <> rest:
      collect_labels_go(rest, List.append(&2, String, labels, acc))

def dedup_labels_go(
  labels: List<&2, String>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match labels:
    case Nil{}:
      List.reverse(&2, String, acc)
    case +label <> rest:
      +keep = Bool.not(List.contains(~String, ~String.eq, acc, label))
      dedup_labels_go(rest, Bool.pick(List<&2, String>, keep, label <> acc, acc))

def database_labels(db: R.CypherDatabase) -> List<&2, String>:
  match db:
    case R.cypher_database{nodes, _}:
      dedup_labels_go(collect_labels_go(nodes, Nil{}), Nil{})

def collect_kinds_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match relationships:
    case Nil{}:
      List.reverse(&2, String, acc)
    case A.cypher_relationship_value{_, kind, _, _, _} <> rest:
      collect_kinds_go(rest, kind <> acc)

def database_kinds(db: R.CypherDatabase) -> List<&2, String>:
  match db:
    case R.cypher_database{_, relationships}:
      dedup_labels_go(collect_kinds_go(relationships, Nil{}), Nil{})

def collect_property_keys_go(
  entries: List<&2, A.CypherMapEntry>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match entries:
    case Nil{}:
      acc
    case A.cypher_map_entry{key, _} <> rest:
      collect_property_keys_go(rest, key <> acc)

def collect_node_keys_go(
  nodes: List<&2, A.CypherNodeValue>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match nodes:
    case Nil{}:
      acc
    case A.cypher_node_value{_, _, properties} <> rest:
      collect_node_keys_go(rest, collect_property_keys_go(properties, acc))

def collect_relationship_keys_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match relationships:
    case Nil{}:
      acc
    case A.cypher_relationship_value{_, _, _, _, properties} <> rest:
      collect_relationship_keys_go(rest, collect_property_keys_go(properties, acc))

def database_property_keys(db: R.CypherDatabase) -> List<&2, String>:
  match db:
    case R.cypher_database{nodes, relationships}:
      dedup_labels_go(
        collect_relationship_keys_go(relationships, collect_node_keys_go(nodes, Nil{})),
        Nil{}
      )

def string_binding_rows_go(
  +column: String,
  values: List<&2, String>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match values:
    case Nil{}:
      List.reverse(&2, List<&2, R.CypherBinding>, acc)
    case value <> rest:
      string_binding_rows_go(column, rest, [R.binding(column, A.cypher_string{value})] <> acc)

def string_binding_rows(
  column: String,
  values: List<&2, String>
) -> List<&2, List<&2, R.CypherBinding>>:
  string_binding_rows_go(column, values, Nil{})

def procedure_is_builtin(kind: CypherProcedureKind) -> Bool:
  match kind:
    case procedure_kind_custom{}:
      False{}
    case _:
      True{}

def procedure_type_base(+type_name: String) -> String:
  Bool.pick(
    String,
    String.ends_with(type_name, "?"),
    String.take(type_name, Nat.sub(String.length(type_name), 1n)),
    type_name
  )

def procedure_type_accepts_base(
  +type_name: String,
  value: A.CypherValue
) -> Bool:
  +actual = R.value_type(value)
  Bool.pick(
    Bool,
    String.eq(type_name, "ANY"),
    True{},
    Bool.pick(
      Bool,
      String.eq(type_name, "NUMBER"),
      Bool.or(String.eq(actual, "integer"), String.eq(actual, "float")),
      Bool.or(
        String.eq(type_name, String.to_upper(actual)),
        Bool.and(String.eq(type_name, "FLOAT"), String.eq(actual, "integer"))
      )
    )
  )

def procedure_type_accepts(type_name: String, value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_null{}:
      True{}
    case _:
      procedure_type_accepts_base(procedure_type_base(type_name), value)

def procedure_args_match_types_go(
  types: List<&2, String>,
  args: List<&2, A.CypherValue>
) -> Bool:
  match types args:
    case Nil{} Nil{}:
      True{}
    case type_name <> rest_types value <> rest_args:
      Bool.and(
        procedure_type_accepts(type_name, value),
        procedure_args_match_types_go(rest_types, rest_args)
      )
    case _ _:
      False{}

# An INTEGER argument for a FLOAT parameter is converted to a float.
def coerce_argument(+type_name: String, +value: A.CypherValue) -> A.CypherValue:
  match value:
    case A.cypher_integer{_}:
      Bool.pick(A.CypherValue, String.eq(procedure_type_base(type_name), "FLOAT"), A.cypher_float{R.integer_to_float(value)}, value)
    case A.cypher_negative_integer{_}:
      Bool.pick(A.CypherValue, String.eq(procedure_type_base(type_name), "FLOAT"), A.cypher_float{R.integer_to_float(value)}, value)
    case _:
      value

def coerce_arguments_go(
  types: List<&2, String>,
  +args: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match types args:
    case type_name <> rest_types value <> rest_args:
      coerce_argument(type_name, value) <> coerce_arguments_go(rest_types, rest_args)
    case _ _:
      args

def table_row_matches_go(
  +row: List<&2, A.CypherMapEntry>,
  input_names: List<&2, String>,
  args: List<&2, A.CypherValue>
) -> Bool:
  match input_names args:
    case Nil{} Nil{}:
      True{}
    case name <> rest_names value <> rest_args:
      Bool.and(
        R.runtime_maybe_fold(
          A.CypherValue,
          Bool,
          R.map_get(name, row),
          False{},
          expected => R.value_eq(expected, value)
        ),
        table_row_matches_go(row, rest_names, rest_args)
      )
    case _ _:
      False{}

def table_output_env_go(
  +row: List<&2, A.CypherMapEntry>,
  output_names: List<&2, String>,
  +acc: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match output_names:
    case Nil{}:
      List.reverse(&2, R.CypherBinding, acc)
    case +name <> rest:
      +value = R.runtime_maybe_fold(
        A.CypherValue,
        A.CypherValue,
        R.map_get(name, row),
        A.cypher_null{},
        value => value
      )
      table_output_env_go(row, rest, R.binding(name, value) <> acc)

def run_table_rows_go(
  rows: List<&2, List<&2, A.CypherMapEntry>>,
  +input_names: List<&2, String>,
  +output_names: List<&2, String>,
  +args: List<&2, A.CypherValue>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      List.reverse(&2, List<&2, R.CypherBinding>, acc)
    case +row <> rest:
      +keep = table_row_matches_go(row, input_names, args)
      +next_acc = Bool.pick(
        List<&2, List<&2, R.CypherBinding>>,
        keep,
        table_output_env_go(row, output_names, Nil{}) <> acc,
        acc
      )
      run_table_rows_go(rest, input_names, output_names, args, next_acc)

def run_table_procedure(
  kind: CypherProcedureKind,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match kind:
    case procedure_kind_table{+input_names, +input_types, +output_names, _, rows}:
      +actual = R.runtime_list_length(A.CypherValue, args)
      +expected = R.runtime_list_length(String, input_names)
      Bool.pick(
        R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
        U32.is_eq(actual, expected),
        Bool.pick(
          R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
          procedure_args_match_types_go(input_types, args),
          R.eval_ok{run_table_rows_go(rows, input_names, output_names, coerce_arguments_go(input_types, args), Nil{})},
          R.eval_error{R.runtime_type_error{"procedure argument", "value"}}
        ),
        R.eval_error{R.runtime_function_arity{"procedure", expected, actual}}
      )
    case _:
      R.eval_error{R.runtime_unknown_function{"procedure"}}

def builtin_run(
  +kind: CypherProcedureKind,
  +db: R.CypherDatabase,
  +args: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match kind:
    case procedure_kind_labels{}:
      match args:
        case Nil{}:
          R.eval_ok{string_binding_rows("label", database_labels(db))}
        case _:
          R.eval_error{R.runtime_function_arity{"db.labels", 0, R.runtime_list_length(A.CypherValue, args)}}
    case procedure_kind_relationship_types{}:
      match args:
        case Nil{}:
          R.eval_ok{string_binding_rows("relationshipType", database_kinds(db))}
        case _:
          R.eval_error{R.runtime_function_arity{"db.relationshipTypes", 0, R.runtime_list_length(A.CypherValue, args)}}
    case procedure_kind_property_keys{}:
      match args:
        case Nil{}:
          R.eval_ok{string_binding_rows("propertyKey", database_property_keys(db))}
        case _:
          R.eval_error{R.runtime_function_arity{"db.propertyKeys", 0, R.runtime_list_length(A.CypherValue, args)}}
    case procedure_kind_table{_, _, _, _, _}:
      run_table_procedure(kind, args)
    case procedure_kind_custom{}:
      R.eval_error{R.runtime_unknown_function{"custom procedure"}}

def default_custom_run(
  procedure: CypherProcedure,
  args: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match procedure:
    case cypher_procedure{namespace, name, _, _}:
      R.eval_error{R.runtime_procedure_error{name}}

def labels_procedure() -> CypherProcedure:
  cypher_procedure{Some{"db"}, "labels", procedure_kind_labels{}, ["label"]}

def relationship_types_procedure() -> CypherProcedure:
  cypher_procedure{Some{"db"}, "relationshipTypes", procedure_kind_relationship_types{}, ["relationshipType"]}

def property_keys_procedure() -> CypherProcedure:
  cypher_procedure{Some{"db"}, "propertyKeys", procedure_kind_property_keys{}, ["propertyKey"]}

def builtin_procedures() -> List<&2, CypherProcedure>:
  [labels_procedure(), relationship_types_procedure(), property_keys_procedure()]

def run_procedure_values(
  +kind: CypherProcedureKind,
  procedure: CypherProcedure,
  +db: R.CypherDatabase,
  +values: List<&2, A.CypherValue>,
  custom_run: CypherProcedure -> List<&2, A.CypherValue> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  Bool.pick(
    R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
    procedure_is_builtin(kind),
    builtin_run(kind, db, values),
    custom_run(procedure, values)
  )

def env_procedure_args_go(
  names: List<&2, String>,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match names:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case +name <> +rest:
      R.runtime_maybe_fold(
        A.CypherValue,
        R.CypherEval<List<&2, A.CypherValue>>,
        R.env_get(name, env),
        R.runtime_maybe_fold(
          A.CypherValue,
          R.CypherEval<List<&2, A.CypherValue>>,
          R.env_get(name, params),
          R.eval_error{R.runtime_unbound_variable{name}},
          value => env_procedure_args_go(rest, env, params, value <> acc)
        ),
        value => env_procedure_args_go(rest, env, params, value <> acc)
      )

def arguments_are_implicit(+expressions: List<&2, A.CypherExpr>) -> Bool:
  match expressions:
    case [A.expr_star{}]:
      True{}
    case _:
      False{}

# Implicit arguments (`CALL ns.proc` without parentheses) are the variables or
# parameters named like the procedure's inputs.
def implicit_procedure_args(
  kind: CypherProcedureKind,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match kind:
    case procedure_kind_table{input_names, _, _, _, _}:
      env_procedure_args_go(input_names, env, params, Nil{})
    case _:
      R.eval_ok{Nil{}}

def procedure_effective_args(
  kind: CypherProcedureKind,
  +expressions: List<&2, A.CypherExpr>,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<List<&2, A.CypherValue>>:
  Bool.pick(
    R.CypherEval<List<&2, A.CypherValue>>,
    arguments_are_implicit(expressions),
    implicit_procedure_args(kind, env, params),
    eval_args_go(fuel, expressions, db, env, params, Nil{})
  )

# Each output row of an in-query call extends the input row it came from.
def extend_rows(
  rows: List<&2, List<&2, R.CypherBinding>>,
  +env: List<&2, R.CypherBinding>
) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> rest:
      List.append(&2, R.CypherBinding, row, env) <> extend_rows(rest, env)

def procedure_columns(+procedure: CypherProcedure) -> List<&2, String>:
  match procedure:
    case cypher_procedure{_, _, _, columns}:
      columns

# A procedure without outputs (void) passes each input row through once.
def void_outputs(
  +columns: List<&2, String>,
  +outputs: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match columns:
    case Nil{}:
      match outputs:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{_}:
          R.eval_ok{[Nil{}]}
    case _:
      outputs

def eval_found_procedure(
  call: A.CypherProcedureCall,
  +procedure: CypherProcedure,
  env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat,
  custom_run: CypherProcedure -> List<&2, A.CypherValue> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  next: List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match call procedure:
    case A.cypher_procedure_call{_, _, args, yields, where_expr} cypher_procedure{_, _, +kind, _}:
      E.eval_fold(
        List<&2, A.CypherValue>,
        R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
        procedure_effective_args(kind, args, env, db, params, fuel),
        error => R.eval_error{error},
        values =>
          E.eval_fold(
            List<&2, List<&2, R.CypherBinding>>,
            R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
            void_outputs(procedure_columns(procedure), run_procedure_values(kind, procedure, db, values, custom_run)),
            error => R.eval_error{error},
            outputs =>
              E.eval_fold(
                List<&2, List<&2, R.CypherBinding>>,
                R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
                filter_procedure_outputs_go(fuel, outputs, yields, where_expr, db, params, Nil{}),
                error => R.eval_error{error},
                next
              )
          )
      )

def eval_procedure_rows_go(
  ~custom_run: CypherProcedure -> List<&2, A.CypherValue> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  +fuel: Nat,
  +call: A.CypherProcedureCall,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, CypherProcedure>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{acc}
        case +env <> rest:
          R.runtime_maybe_fold(
            CypherProcedure,
            R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
            procedure_find(call, procedures),
            unknown_procedure_error(call),
            procedure =>
              eval_found_procedure(
                call,
                procedure,
                env,
                db,
                params,
                next_fuel,
                custom_run,
                filtered => eval_procedure_rows_go(
                  ~custom_run,
                  next_fuel,
                  call,
                  rest,
                  db,
                  params,
                  procedures,
                  List.append(&2, List<&2, R.CypherBinding>, acc, extend_rows(filtered, env))
                )
              )
          )

def eval_procedure_call(
  ~custom_run: CypherProcedure -> List<&2, A.CypherValue> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  call: A.CypherProcedureCall,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, CypherProcedure>,
  fuel: Nat
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  eval_procedure_rows_go(~custom_run, fuel, call, rows, db, params, procedures, Nil{})

def eval_default_procedure_call(
  call: A.CypherProcedureCall,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, CypherProcedure>,
  fuel: Nat
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  eval_procedure_call(~default_custom_run, call, rows, db, params, procedures, fuel)

# --- Laws --------------------------------------------------------------------

def sample_label_database() -> R.CypherDatabase:
  R.cypher_database{
    [
      A.cypher_node_value{"a", ["Person"], Nil{}},
      A.cypher_node_value{"b", ["Person", "Company"], Nil{}},
    ],
    Nil{},
  }

def sample_procedure() -> CypherProcedure:
  cypher_procedure{Some{"test"}, "echo", procedure_kind_custom{}, ["value"]}

def sample_procedure_run(
  procedure: CypherProcedure,
  args: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match args:
    case Nil{}:
      R.eval_ok{Nil{}}
    case value <> _:
      R.eval_ok{[[R.binding("value", value)]]}

def eval_sample_procedure_call(
  call: A.CypherProcedureCall,
  rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, CypherProcedure>,
  fuel: Nat
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  eval_procedure_call(~sample_procedure_run, call, rows, db, params, procedures, fuel)

law procedure_yield_alias:
  {eval_sample_procedure_call(
    A.cypher_procedure_call{
      Some{"test"},
      "echo",
      [A.expr_literal{A.cypher_integer{7}}],
      [A.cypher_yield_item{"value", Some{"answer"}}],
      None{},
    },
    [Nil{}],
    R.empty_database(),
    Nil{},
    [sample_procedure()],
    256n
  ) == R.eval_ok{[[R.binding("answer", A.cypher_integer{7})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def procedure_yield_alias():
  {==}

law procedure_where_filters_output:
  {eval_sample_procedure_call(
    A.cypher_procedure_call{
      Some{"test"},
      "echo",
      [A.expr_literal{A.cypher_integer{7}}],
      Nil{},
      Some{A.expr_binary{A.binary_gt{}, A.expr_variable{"value"}, A.expr_literal{A.cypher_integer{10}}}},
    },
    [Nil{}],
    R.empty_database(),
    Nil{},
    [sample_procedure()],
    256n
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def procedure_where_filters_output():
  {==}

def sample_table_procedure() -> CypherProcedure:
  cypher_procedure{
    Some{"test"},
    "table",
    procedure_kind_table{
      ["in"],
      ["INTEGER"],
      ["out"],
      ["INTEGER"],
      [
        [
          A.cypher_map_entry{"in", A.cypher_integer{1}},
          A.cypher_map_entry{"out", A.cypher_integer{2}},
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
      [A.expr_literal{A.cypher_integer{1}}],
      Nil{},
      None{},
    },
    [Nil{}],
    R.empty_database(),
    Nil{},
    [sample_table_procedure()],
    256n
  ) == R.eval_ok{[[R.binding("out", A.cypher_integer{2})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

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
    builtin_procedures(),
    256n
  ) == R.eval_ok{
    [
      [R.binding("label", A.cypher_string{"Person"})],
      [R.binding("label", A.cypher_string{"Company"})],
    ]
  } : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def builtin_labels_are_distinct():
  {==}
