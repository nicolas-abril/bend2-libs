import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as P
import ./PatternCreate.bend as C
import ./BasicUpdateEval.bend as B
import ./UpdateEval.bend as UE

# The laws of UpdateEval.bend.

# --- Public API ---------------------------------------------------------------

def apply_updating_clause(
  clause: A.CypherUpdatingClause,
  state: UE.CypherUpdateState,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<UE.CypherUpdateState>:
  UE.apply_updating_clauses([clause], state, params)

# --- Closed conformance fixtures and laws -------------------------------------

def ue_list(items: List<&2, A.CypherValue>) -> A.CypherExpr:
  A.expr_literal{A.cypher_list{items}}

def ue_rp(
  variable: Maybe<&2, String>,
  range: A.CypherRange
) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{
    A.direction_right{},
    variable,
    ["KNOWS"],
    range,
    None{},
    None{},
  }

def ue_single(
  variable: String,
  labels: List<&2, String>,
  properties: Maybe<&2, A.CypherExpr>
) -> A.CypherPattern:
  A.cypher_pattern{[
    A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{variable}, labels, properties, None{}}, Nil{}}}
  ]}

def ue_edge(range: A.CypherRange) -> A.CypherPattern:
  A.cypher_pattern{[
    A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
      [A.cypher_relationship_segment{ue_rp(Some{"r"}, range), A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}}}]
    }}
  ]}

def ue_run_clause(
  clause: A.CypherUpdatingClause,
  state: UE.CypherUpdateState
) -> R.CypherEval<UE.CypherUpdateState>:
  apply_updating_clause(clause, state, Nil{})

def ue_run_clauses(
  clauses: List<&2, A.CypherUpdatingClause>,
  state: UE.CypherUpdateState
) -> R.CypherEval<UE.CypherUpdateState>:
  UE.apply_updating_clauses(clauses, state, Nil{})

def ue_existing_node() -> A.CypherNodeValue:
  A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.int(20)}]}

def ue_existing_state() -> UE.CypherUpdateState:
  UE.cypher_update_state{
    R.cypher_database{[ue_existing_node()], Nil{}},
    [[R.cypher_binding{"a", A.cypher_node{ue_existing_node()}}]],
    9
  }

def ue_name_pattern() -> A.CypherPattern:
  ue_single("n", ["Person"], Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Ada"}}}]}})

def ue_set_property(variable: String, key: String, value: A.CypherExpr) -> A.CypherSetItem:
  A.set_property{A.expr_property{A.expr_variable{variable}, key}, value}

def ue_create_value_pattern(variable: String) -> A.CypherPattern:
  ue_single(
    variable,
    ["Tmp"],
    Some{A.expr_map{[A.cypher_map_entry_expr{"value", A.expr_variable{"x"}}]}}
  )

law update_empty_clauses_preserve_state:
  {ue_run_clauses(Nil{}, ue_existing_state()) == R.eval_ok{ue_existing_state()} : R.CypherEval<UE.CypherUpdateState>}

def update_empty_clauses_preserve_state():
  {==}

law update_create_runs_per_row_with_deterministic_ids:
  {ue_run_clause(
    A.clause_create{ue_single("n", ["Person"], None{})},
    UE.cypher_update_state{
      R.empty_database(),
      [
        [R.cypher_binding{"row", A.int(1)}],
        [R.cypher_binding{"row", A.int(2)}],
      ],
      5
    }
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[
      A.cypher_node_value{"n5", ["Person"], Nil{}},
      A.cypher_node_value{"n6", ["Person"], Nil{}},
    ], Nil{}},
    [
      [R.cypher_binding{"row", A.int(1)}, R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"n5", ["Person"], Nil{}}}}],
      [R.cypher_binding{"row", A.int(2)}, R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"n6", ["Person"], Nil{}}}}],
    ],
    7
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_create_runs_per_row_with_deterministic_ids():
  {==}

law update_create_chain_allocates_nodes_and_relationships_in_order:
  {ue_run_clause(
    A.clause_create{ue_edge(A.range_none{})},
    UE.cypher_update_state{R.empty_database(), [Nil{}], 3}
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{
      [A.cypher_node_value{"n3", Nil{}, Nil{}}, A.cypher_node_value{"n4", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r3", "KNOWS", "n3", "n4", Nil{}}]
    },
    [[
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n3", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r3", "KNOWS", "n3", "n4", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n4", Nil{}, Nil{}}}},
    ]],
    5
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_create_chain_allocates_nodes_and_relationships_in_order():
  {==}

law update_clauses_run_left_to_right:
  {ue_run_clauses(
    [
      A.clause_set{[A.set_variable{"x", A.expr_literal{A.int(1)}}]},
      A.clause_set{[A.set_variable{"x", A.expr_binary{A.binary_add{}, A.expr_variable{"x"}, A.expr_literal{A.int(1)}} }]},
    ],
    UE.cypher_update_state{R.empty_database(), [Nil{}], 4}
  ) == R.eval_ok{UE.cypher_update_state{
    R.empty_database(),
    [[R.cypher_binding{"x", A.int(2)}]],
    4
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_clauses_run_left_to_right():
  {==}

law update_create_then_set_uses_created_binding:
  {ue_run_clauses(
    [
      A.clause_create{ue_single("n", ["Person"], None{})},
      A.clause_set{[ue_set_property("n", "age", A.expr_literal{A.int(21)})]},
    ],
    UE.cypher_update_state{R.empty_database(), [Nil{}], 0}
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[A.cypher_node_value{"n0", ["Person"], [A.cypher_map_entry{"age", A.int(21)}]}], Nil{}},
    [[R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"n0", ["Person"], [A.cypher_map_entry{"age", A.int(21)}]}}}]],
    1
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_create_then_set_uses_created_binding():
  {==}

law update_set_delegates_to_basic_update:
  {ue_run_clause(
    A.clause_set{[ue_set_property("a", "age", A.expr_literal{A.int(21)})]},
    ue_existing_state()
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.int(21)}]}], Nil{}},
    [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.int(21)}]}}}]],
    9
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_set_delegates_to_basic_update():
  {==}

law update_remove_delegates_to_basic_update:
  {ue_run_clause(
    A.clause_remove{[A.remove_property{A.expr_property{A.expr_variable{"a"}, "age"}}]},
    ue_existing_state()
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[A.cypher_node_value{"a", ["Person"], Nil{}}], Nil{}},
    [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", ["Person"], Nil{}}}}]],
    9
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_remove_delegates_to_basic_update():
  {==}

law update_delete_delegates_to_basic_update:
  {ue_run_clause(
    A.clause_delete{False{}, [A.expr_variable{"a"}]},
    ue_existing_state()
  ) == R.eval_ok{UE.cypher_update_state{
    R.empty_database(),
    [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"deleted:a", ["Person"], [A.cypher_map_entry{"age", A.int(20)}]}}}]],
    9
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_delete_delegates_to_basic_update():
  {==}

law update_merge_creates_and_runs_only_on_create:
  {ue_run_clause(
    A.clause_merge{
      ue_name_pattern(),
      [
        A.merge_on_create{[ue_set_property("n", "age", A.expr_literal{A.int(37)})]},
        A.merge_on_match{[ue_set_property("n", "age", A.expr_literal{A.int(99)})]},
      ]
    },
    UE.cypher_update_state{R.empty_database(), [Nil{}], 0}
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[A.cypher_node_value{"n0", ["Person"], [
      A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
      A.cypher_map_entry{"age", A.int(37)},
    ]}], Nil{}},
    [[R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"n0", ["Person"], [
      A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
      A.cypher_map_entry{"age", A.int(37)},
    ]}}}]],
    1
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_merge_creates_and_runs_only_on_create():
  {==}

# every match is a row, in match order, and ON MATCH runs on each
law update_merge_runs_on_match_on_every_match:
  {ue_run_clause(
    A.clause_merge{
      ue_name_pattern(),
      [
        A.merge_on_create{[ue_set_property("n", "age", A.expr_literal{A.int(1)})]},
        A.merge_on_match{[ue_set_property("n", "age", A.expr_literal{A.int(99)})]},
      ]
    },
    UE.cypher_update_state{
      R.cypher_database{[
        A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(20)}]},
        A.cypher_node_value{"b", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(30)}]},
      ], Nil{}},
      [Nil{}],
      7
    }
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[
      A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(99)}]},
      A.cypher_node_value{"b", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(99)}]},
    ], Nil{}},
    [
      [R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(99)}]}}}],
      [R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"b", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(99)}]}}}],
    ],
    7
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_merge_runs_on_match_on_every_match():
  {==}

def ue_ada(id: String) -> A.CypherNodeValue:
  A.cypher_node_value{id, ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}

# each input row's matches come in match order, after the rows before it
law update_merge_rows_in_match_order:
  {ue_run_clause(
    A.clause_merge{ue_name_pattern(), Nil{}},
    UE.cypher_update_state{
      R.cypher_database{[ue_ada("a"), ue_ada("b")], Nil{}},
      [[R.cypher_binding{"i", A.int(1)}], [R.cypher_binding{"i", A.int(2)}]],
      3
    }
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[ue_ada("a"), ue_ada("b")], Nil{}},
    [
      [R.cypher_binding{"i", A.int(1)}, R.cypher_binding{"n", A.cypher_node{ue_ada("a")}}],
      [R.cypher_binding{"i", A.int(1)}, R.cypher_binding{"n", A.cypher_node{ue_ada("b")}}],
      [R.cypher_binding{"i", A.int(2)}, R.cypher_binding{"n", A.cypher_node{ue_ada("a")}}],
      [R.cypher_binding{"i", A.int(2)}, R.cypher_binding{"n", A.cypher_node{ue_ada("b")}}],
    ],
    3
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_merge_rows_in_match_order():
  {==}

law update_merge_without_actions_preserves_next_id:
  {ue_run_clause(
    A.clause_merge{ue_name_pattern(), Nil{}},
    UE.cypher_update_state{
      R.cypher_database{[A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}], Nil{}},
      [Nil{}],
      12
    }
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}], Nil{}},
    [[R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}}}]],
    12
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_merge_without_actions_preserves_next_id():
  {==}

law update_foreach_single_create_scopes_loop_bindings:
  {ue_run_clause(
    A.clause_foreach{
      "x",
      ue_list([A.int(1)]),
      [A.clause_create{ue_create_value_pattern("n")}]
    },
    UE.cypher_update_state{R.empty_database(), [[R.cypher_binding{"x", A.int(99)}]], 0}
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[A.cypher_node_value{"n0", ["Tmp"], [A.cypher_map_entry{"value", A.int(1)}]}], Nil{}},
    [[R.cypher_binding{"x", A.int(99)}]],
    1
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_single_create_scopes_loop_bindings():
  {==}

law update_foreach_multiple_iterations_thread_ids:
  {ue_run_clause(
    A.clause_foreach{
      "x",
      ue_list([A.int(1), A.int(2), A.int(3)]),
      [A.clause_create{ue_create_value_pattern("n")}]
    },
    UE.cypher_update_state{R.empty_database(), [[R.cypher_binding{"row", A.int(7)}]], 0}
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[
      A.cypher_node_value{"n0", ["Tmp"], [A.cypher_map_entry{"value", A.int(1)}]},
      A.cypher_node_value{"n1", ["Tmp"], [A.cypher_map_entry{"value", A.int(2)}]},
      A.cypher_node_value{"n2", ["Tmp"], [A.cypher_map_entry{"value", A.int(3)}]},
    ], Nil{}},
    [[R.cypher_binding{"row", A.int(7)}]],
    3
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_multiple_iterations_thread_ids():
  {==}

law update_foreach_nested_clauses_thread_graph_and_ids:
  {ue_run_clause(
    A.clause_foreach{
      "x",
      ue_list([A.int(1), A.int(2)]),
      [A.clause_foreach{
        "y",
        ue_list([A.int(10), A.int(20)]),
        [A.clause_create{ue_single(
          "n",
          ["Tmp"],
          Some{A.expr_map{[
            A.cypher_map_entry_expr{"x", A.expr_variable{"x"}},
            A.cypher_map_entry_expr{"y", A.expr_variable{"y"}},
          ]}}
        )}]
      }]
    },
    UE.cypher_update_state{R.empty_database(), [[R.cypher_binding{"row", A.int(7)}]], 0}
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[
      A.cypher_node_value{"n0", ["Tmp"], [A.cypher_map_entry{"x", A.int(1)}, A.cypher_map_entry{"y", A.int(10)}]},
      A.cypher_node_value{"n1", ["Tmp"], [A.cypher_map_entry{"x", A.int(1)}, A.cypher_map_entry{"y", A.int(20)}]},
      A.cypher_node_value{"n2", ["Tmp"], [A.cypher_map_entry{"x", A.int(2)}, A.cypher_map_entry{"y", A.int(10)}]},
      A.cypher_node_value{"n3", ["Tmp"], [A.cypher_map_entry{"x", A.int(2)}, A.cypher_map_entry{"y", A.int(20)}]},
    ], Nil{}},
    [[R.cypher_binding{"row", A.int(7)}]],
    4
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_nested_clauses_thread_graph_and_ids():
  {==}

law update_foreach_set_threads_database_between_iterations:
  {ue_run_clause(
    A.clause_foreach{
      "x",
      ue_list([A.int(2), A.int(3)]),
      [A.clause_set{[ue_set_property(
        "n",
        "value",
        A.expr_binary{A.binary_add{}, A.expr_property{A.expr_variable{"n"}, "value"}, A.expr_variable{"x"}}
      )]}]
    },
    UE.cypher_update_state{
      R.cypher_database{[A.cypher_node_value{"n", ["Tmp"], [A.cypher_map_entry{"value", A.int(1)}]}], Nil{}},
      [[R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"n", ["Tmp"], [A.cypher_map_entry{"value", A.int(1)}]}}}]],
      8
    }
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[A.cypher_node_value{"n", ["Tmp"], [A.cypher_map_entry{"value", A.int(6)}]}], Nil{}},
    [[R.cypher_binding{"n", A.cypher_node{A.cypher_node_value{"n", ["Tmp"], [A.cypher_map_entry{"value", A.int(6)}]}}}]],
    8
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_set_threads_database_between_iterations():
  {==}

law update_foreach_empty_list_preserves_state:
  {ue_run_clause(
    A.clause_foreach{"x", ue_list(Nil{}), [A.clause_create{ue_create_value_pattern("n")}]},
    ue_existing_state()
  ) == R.eval_ok{ue_existing_state()} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_empty_list_preserves_state():
  {==}

law update_foreach_runs_per_outer_row:
  {ue_run_clause(
    A.clause_foreach{
      "x",
      A.expr_variable{"items"},
      [A.clause_create{ue_create_value_pattern("n")}]
    },
    UE.cypher_update_state{
      R.empty_database(),
      [
        [R.cypher_binding{"items", A.cypher_list{[A.int(1)]}}, R.cypher_binding{"row", A.int(1)}],
        [R.cypher_binding{"items", A.cypher_list{[A.int(2), A.int(3)]}}, R.cypher_binding{"row", A.int(2)}],
      ],
      0
    }
  ) == R.eval_ok{UE.cypher_update_state{
    R.cypher_database{[
      A.cypher_node_value{"n0", ["Tmp"], [A.cypher_map_entry{"value", A.int(1)}]},
      A.cypher_node_value{"n1", ["Tmp"], [A.cypher_map_entry{"value", A.int(2)}]},
      A.cypher_node_value{"n2", ["Tmp"], [A.cypher_map_entry{"value", A.int(3)}]},
    ], Nil{}},
    [
      [R.cypher_binding{"items", A.cypher_list{[A.int(1)]}}, R.cypher_binding{"row", A.int(1)}],
      [R.cypher_binding{"items", A.cypher_list{[A.int(2), A.int(3)]}}, R.cypher_binding{"row", A.int(2)}],
    ],
    3
  }} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_runs_per_outer_row():
  {==}

law update_create_invalid_range_is_an_error:
  {ue_run_clause(
    A.clause_create{ue_edge(A.range_exact{2})},
    UE.cypher_update_state{R.empty_database(), [Nil{}], 0}
  ) == R.eval_error{R.runtime_parse_error{"CREATE only supports range_none or range_exact 1", 0}} : R.CypherEval<UE.CypherUpdateState>}

def update_create_invalid_range_is_an_error():
  {==}

law update_create_id_overflow_is_an_error:
  {ue_run_clause(
    A.clause_create{ue_single("n", Nil{}, None{})},
    UE.cypher_update_state{R.empty_database(), [Nil{}], 4294967295}
  ) == R.eval_error{R.runtime_integer_overflow{}} : R.CypherEval<UE.CypherUpdateState>}

def update_create_id_overflow_is_an_error():
  {==}

law update_set_unbound_variable_is_an_error:
  {ue_run_clause(
    A.clause_set{[ue_set_property("missing", "value", A.expr_literal{A.int(1)})]},
    UE.cypher_update_state{R.empty_database(), [Nil{}], 0}
  ) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<UE.CypherUpdateState>}

def update_set_unbound_variable_is_an_error():
  {==}

law update_delete_connected_node_is_an_error:
  {ue_run_clause(
    A.clause_delete{False{}, [A.expr_variable{"a"}]},
    UE.cypher_update_state{
      R.cypher_database{
        [A.cypher_node_value{"a", Nil{}, Nil{}}, A.cypher_node_value{"b", Nil{}, Nil{}}],
        [A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}]
      },
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}}}]],
      0
    }
  ) == R.eval_error{R.runtime_entity_in_use{"node", "a"}} : R.CypherEval<UE.CypherUpdateState>}

def update_delete_connected_node_is_an_error():
  {==}

law update_merge_create_missing_parameter_is_an_error:
  {apply_updating_clause(
    A.clause_merge{
      ue_single("n", Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"value", A.expr_parameter{"wanted"}}]}}),
      Nil{}
    },
    UE.cypher_update_state{R.empty_database(), [Nil{}], 0},
    Nil{}
  ) == R.eval_error{R.runtime_missing_parameter{"wanted"}} : R.CypherEval<UE.CypherUpdateState>}

def update_merge_create_missing_parameter_is_an_error():
  {==}

law update_foreach_non_list_is_an_error:
  {ue_run_clause(
    A.clause_foreach{"x", A.expr_literal{A.int(1)}, [A.clause_create{ue_create_value_pattern("n")}]},
    UE.cypher_update_state{R.empty_database(), [Nil{}], 0}
  ) == R.eval_error{R.runtime_type_error{"list", "integer"}} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_non_list_is_an_error():
  {==}

law update_foreach_nested_error_propagates:
  {ue_run_clause(
    A.clause_foreach{
      "x",
      ue_list([A.int(1)]),
      [A.clause_set{[ue_set_property("missing", "value", A.expr_literal{A.int(1)})]}]
    },
    UE.cypher_update_state{R.empty_database(), [Nil{}], 0}
  ) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<UE.CypherUpdateState>}

def update_foreach_nested_error_propagates():
  {==}

law update_create_with_no_rows_preserves_state:
  {ue_run_clause(
    A.clause_create{ue_single("n", Nil{}, None{})},
    UE.cypher_update_state{R.empty_database(), Nil{}, 6}
  ) == R.eval_ok{UE.cypher_update_state{R.empty_database(), Nil{}, 6}} : R.CypherEval<UE.CypherUpdateState>}

def update_create_with_no_rows_preserves_state():
  {==}
