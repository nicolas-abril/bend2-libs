import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternCreate.bend as C

# The laws of PatternCreate.bend.

# --- Closed conformance fixtures and laws -------------------------------------

def pc_run(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  next_id: U32
) -> R.CypherEval<C.CypherCreateState>:
  C.create_pattern(pattern, db, env, params, 256n, next_id)

def pc_run_fuel(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  fuel: Nat,
  next_id: U32
) -> R.CypherEval<C.CypherCreateState>:
  C.create_pattern(pattern, db, env, params, fuel, next_id)

def pc_plain_node(variable: String) -> A.CypherNodePattern:
  A.cypher_node_pattern{Some{variable}, Nil{}, None{}, None{}}

def pc_plain_rel(
  direction: A.CypherDirection,
  variable: String,
  range: A.CypherRange
) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{direction, Some{variable}, ["KNOWS"], range, None{}, None{}}

def pc_single(variable: String) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node(variable), Nil{}}}]}

def pc_create_second(first: C.CypherCreateState) -> R.CypherEval<C.CypherCreateState>:
  match first:
    case C.cypher_create_state{db, env, next_id}:
      C.create_pattern(pc_single("b"), db, env, Nil{}, 256n, next_id)

def pc_create_twice() -> R.CypherEval<C.CypherCreateState>:
  R.eval_bind(
    C.CypherCreateState,
    C.CypherCreateState,
    C.create_pattern(pc_single("a"), R.empty_database(), Nil{}, Nil{}, 256n, 0),
    first => pc_create_second(first)
  )

def pc_edge_pattern(
  direction: A.CypherDirection,
  range: A.CypherRange
) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
    pc_plain_node("a"),
    [A.cypher_relationship_segment{pc_plain_rel(direction, "r", range), pc_plain_node("b")}]
  }}]}

def pc_existing_b() -> A.CypherNodeValue:
  A.cypher_node_value{"b", ["Person"], Nil{}}

law create_single_node:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
      Nil{}
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", ["Person"], Nil{}}], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", ["Person"], Nil{}}}}],
    1
  }} : R.CypherEval<C.CypherCreateState>}

def create_single_node():
  {==}

law create_multiple_nodes:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("a"), Nil{}}},
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("b"), Nil{}}},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_multiple_nodes():
  {==}

law create_bound_variable_with_new_labels_is_error:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"n"}, ["Foo"], None{}, None{}}, Nil{}}},
      A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"n"}, ["Bar"], None{}, None{}}, Nil{}}},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_variable_bound{"n"}} : R.CypherEval<C.CypherCreateState>}

def create_bound_variable_with_new_labels_is_error():
  {==}

law create_anonymous_relationship:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{None{}, ["Start"], None{}, None{}},
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, None{}, ["KNOWS"], A.range_none{}, None{}, None{}},
        A.cypher_node_pattern{None{}, ["Person"], None{}, None{}}
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", ["Start"], Nil{}}, A.cypher_node_value{"n1", ["Person"], Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    Nil{},
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_anonymous_relationship():
  {==}

law create_left_relationship:
  {pc_run(
    pc_edge_pattern(A.direction_left{}, A.range_none{}),
    R.empty_database(), Nil{}, Nil{}, 0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_left_relationship():
  {==}

law create_bidirectional_relationship:
  {pc_run(
    pc_edge_pattern(A.direction_both{}, A.range_none{}),
    R.empty_database(), Nil{}, Nil{}, 0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_bidirectional_relationship():
  {==}

law create_undirected_relationship:
  {pc_run(
    pc_edge_pattern(A.direction_none{}, A.range_none{}),
    R.empty_database(), Nil{}, Nil{}, 0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_undirected_relationship():
  {==}

law create_multiple_chain_segments:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [
        A.cypher_relationship_segment{pc_plain_rel(A.direction_right{}, "r", A.range_none{}), pc_plain_node("b")},
        A.cypher_relationship_segment{pc_plain_rel(A.direction_right{}, "s", A.range_exact{1}), pc_plain_node("c")},
      ]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}, A.cypher_node_value{"n2", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}, A.cypher_relationship_value{"r1", "KNOWS", "n1", "n2", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"s", A.cypher_relationship{A.cypher_relationship_value{"r1", "KNOWS", "n1", "n2", Nil{}}}},
      R.cypher_binding{"c", A.cypher_node{A.cypher_node_value{"n2", Nil{}, Nil{}}}},
    ],
    3
  }} : R.CypherEval<C.CypherCreateState>}

def create_multiple_chain_segments():
  {==}

law create_evaluates_all_pattern_fields:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{
        Some{"a"},
        ["Person", "Active"],
        Some{A.expr_map{[
          A.cypher_map_entry_expr{"name", A.expr_parameter{"wanted"}},
          A.cypher_map_entry_expr{"score", A.expr_binary{A.binary_add{}, A.expr_variable{"base"}, A.expr_literal{A.int(2)}}},
        ]}},
        Some{A.expr_binary{A.binary_gt{}, A.expr_property{A.expr_variable{"a"}, "score"}, A.expr_literal{A.int(4)}}}
      },
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{
          A.direction_right{},
          Some{"r"},
          ["KNOWS"],
          A.range_exact{1},
          Some{A.expr_map{[
            A.cypher_map_entry_expr{"since", A.expr_parameter{"since"}},
            A.cypher_map_entry_expr{"active", A.expr_literal{A.cypher_bool{True{}}}},
          ]}},
          Some{A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_variable{"r"}, "since"}, A.expr_literal{A.int(2020)}}}
        },
        A.cypher_node_pattern{
          Some{"b"},
          ["Person"],
          Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Bob"}}}]}},
          Some{A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_variable{"b"}, "name"}, A.expr_literal{A.cypher_string{"Bob"}}}}
        }
      }]
    }}]},
    R.empty_database(),
    [R.cypher_binding{"base", A.int(3)}],
    [R.cypher_binding{"wanted", A.cypher_string{"Ada"}}, R.cypher_binding{"since", A.int(2020)}],
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [
        A.cypher_node_value{"n0", ["Person", "Active"], [
          A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
          A.cypher_map_entry{"score", A.int(5)},
        ]},
        A.cypher_node_value{"n1", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Bob"}}]},
      ],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", [
        A.cypher_map_entry{"since", A.int(2020)},
        A.cypher_map_entry{"active", A.cypher_bool{True{}}},
      ]}]
    },
    [
      R.cypher_binding{"base", A.int(3)},
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", ["Person", "Active"], [
        A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
        A.cypher_map_entry{"score", A.int(5)},
      ]}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", [
        A.cypher_map_entry{"since", A.int(2020)},
        A.cypher_map_entry{"active", A.cypher_bool{True{}}},
      ]}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Bob"}}]}}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_evaluates_all_pattern_fields():
  {==}

law create_reuses_bound_start_endpoint:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}],
    Nil{},
    4
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [E.sample_runtime_node(), A.cypher_node_value{"n4", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r4", "KNOWS", "a", "n4", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r4", "KNOWS", "a", "n4", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n4", Nil{}, Nil{}}}},
    ],
    5
  }} : R.CypherEval<C.CypherCreateState>}

def create_reuses_bound_start_endpoint():
  {==}

law create_reuses_both_bound_endpoints:
  {pc_run(
    pc_edge_pattern(A.direction_right{}, A.range_none{}),
    R.cypher_database{[E.sample_runtime_node(), pc_existing_b()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}, R.cypher_binding{"b", A.cypher_node{pc_existing_b()}}],
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{[E.sample_runtime_node(), pc_existing_b()], [A.cypher_relationship_value{"r0", "KNOWS", "a", "b", Nil{}}]},
    [
      R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}},
      R.cypher_binding{"b", A.cypher_node{pc_existing_b()}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "a", "b", Nil{}}}},
    ],
    1
  }} : R.CypherEval<C.CypherCreateState>}

def create_reuses_both_bound_endpoints():
  {==}

law create_reuses_node_from_earlier_part:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("a"), Nil{}}},
      A.pattern_part_named{"p", A.cypher_pattern_chain{
        pc_plain_node("a"),
        [A.cypher_relationship_segment{
          A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
          pc_plain_node("b")
        }]
      }},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}},
      ]}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_reuses_node_from_earlier_part():
  {==}

law create_named_single_node_path:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{pc_plain_node("a"), Nil{}}}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}]}},
    ],
    1
  }} : R.CypherEval<C.CypherCreateState>}

def create_named_single_node_path():
  {==}

law create_named_relationship_path:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_left{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}},
      ]}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_named_relationship_path():
  {==}

law create_named_self_loop_path:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_both{}, Some{"r"}, ["LOOP"], A.range_none{}, None{}, None{}},
        pc_plain_node("a")
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}], [A.cypher_relationship_value{"r0", "LOOP", "n0", "n0", Nil{}}]},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "LOOP", "n0", "n0", Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "LOOP", "n0", "n0", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
      ]}},
    ],
    1
  }} : R.CypherEval<C.CypherCreateState>}

def create_named_self_loop_path():
  {==}

law create_multiple_named_and_anonymous_parts:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_named{"p", A.cypher_pattern_chain{
        pc_plain_node("a"),
        [A.cypher_relationship_segment{
          A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
          pc_plain_node("b")
        }]
      }},
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("c"), Nil{}}},
      A.pattern_part_named{"q", A.cypher_pattern_chain{pc_plain_node("d"), Nil{}}},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [
        A.cypher_node_value{"n0", Nil{}, Nil{}},
        A.cypher_node_value{"n1", Nil{}, Nil{}},
        A.cypher_node_value{"n2", Nil{}, Nil{}},
        A.cypher_node_value{"n3", Nil{}, Nil{}},
      ],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}},
      ]}},
      R.cypher_binding{"c", A.cypher_node{A.cypher_node_value{"n2", Nil{}, Nil{}}}},
      R.cypher_binding{"d", A.cypher_node{A.cypher_node_value{"n3", Nil{}, Nil{}}}},
      R.cypher_binding{"q", A.cypher_path{[A.cypher_node{A.cypher_node_value{"n3", Nil{}, Nil{}}}]}},
    ],
    4
  }} : R.CypherEval<C.CypherCreateState>}

def create_multiple_named_and_anonymous_parts():
  {==}

law create_ids_start_at_next_id:
  {pc_run(
    pc_edge_pattern(A.direction_right{}, A.range_none{}),
    R.empty_database(),
    Nil{},
    Nil{},
    7
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n7", Nil{}, Nil{}}, A.cypher_node_value{"n8", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r7", "KNOWS", "n7", "n8", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n7", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r7", "KNOWS", "n7", "n8", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n8", Nil{}, Nil{}}}},
    ],
    9
  }} : R.CypherEval<C.CypherCreateState>}

def create_ids_start_at_next_id():
  {==}

law create_ids_are_deterministic:
  {pc_run(
    pc_edge_pattern(A.direction_none{}, A.range_exact{1}),
    R.empty_database(),
    Nil{},
    Nil{},
    11
  ) == pc_run(
    pc_edge_pattern(A.direction_none{}, A.range_exact{1}),
    R.empty_database(),
    Nil{},
    Nil{},
    11
  ) : R.CypherEval<C.CypherCreateState>}

def create_ids_are_deterministic():
  {==}

law create_next_id_supports_subsequent_calls:
  {pc_create_twice() == R.eval_ok{C.cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<C.CypherCreateState>}

def create_next_id_supports_subsequent_calls():
  {==}

law create_preserves_existing_database:
  {pc_run(
    pc_single("a"),
    R.cypher_database{
      [A.cypher_node_value{"old", ["Existing"], Nil{}}],
      [A.cypher_relationship_value{"old-r", "OLD", "old", "old", Nil{}}]
    },
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"old", ["Existing"], Nil{}}, A.cypher_node_value{"n0", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"old-r", "OLD", "old", "old", Nil{}}]
    },
    [R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}}],
    1
  }} : R.CypherEval<C.CypherCreateState>}

def create_preserves_existing_database():
  {==}

law create_empty_pattern_preserves_state:
  {C.create_pattern(
    A.cypher_pattern{Nil{}},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"x", A.int(9)}],
    Nil{},
    8n,
    5
  ) == R.eval_ok{C.cypher_create_state{
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"x", A.int(9)}],
    5
  }} : R.CypherEval<C.CypherCreateState>}

def create_empty_pattern_preserves_state():
  {==}

def pc_invalid_range(+range: A.CypherRange) -> R.CypherEval<C.CypherCreateState>:
  pc_run(pc_edge_pattern(A.direction_right{}, range), R.empty_database(), Nil{}, Nil{}, 0)

def pc_range_error() -> R.CypherEval<C.CypherCreateState>:
  R.eval_error{R.runtime_parse_error{"CREATE only supports range_none or range_exact 1", 0}}

law create_rejects_exact_zero_range:
  {pc_invalid_range(A.range_exact{0}) == pc_range_error() : R.CypherEval<C.CypherCreateState>}

def create_rejects_exact_zero_range():
  {==}

law create_rejects_exact_two_range:
  {pc_invalid_range(A.range_exact{2}) == pc_range_error() : R.CypherEval<C.CypherCreateState>}

def create_rejects_exact_two_range():
  {==}

law create_rejects_unbounded_range:
  {pc_invalid_range(A.range_bounds{None{}, None{}}) == pc_range_error() : R.CypherEval<C.CypherCreateState>}

def create_rejects_unbounded_range():
  {==}

law create_rejects_bounded_range_even_when_one:
  {pc_invalid_range(A.range_bounds{Some{1}, Some{1}}) == pc_range_error() : R.CypherEval<C.CypherCreateState>}

def create_rejects_bounded_range_even_when_one():
  {==}

def pc_missing_node_property() -> R.CypherEval<C.CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_variable{"missing"}}]}}, None{}},
      Nil{}
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

def pc_missing_node_predicate() -> R.CypherEval<C.CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, Some{A.expr_variable{"missing"}}},
      Nil{}
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

def pc_missing_relationship_property() -> R.CypherEval<C.CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, Nil{}, A.range_none{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_variable{"missing"}}]}}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

law create_missing_node_property_variable:
  {pc_missing_node_property() == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<C.CypherCreateState>}

def create_missing_node_property_variable():
  {==}

law create_missing_node_predicate_variable:
  {pc_missing_node_predicate() == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<C.CypherCreateState>}

def create_missing_node_predicate_variable():
  {==}

law create_missing_relationship_property_variable:
  {pc_missing_relationship_property() == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<C.CypherCreateState>}

def create_missing_relationship_property_variable():
  {==}

law create_missing_parameter:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_parameter{"missing"}}]}}, None{}},
      Nil{}
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_missing_parameter{"missing"}} : R.CypherEval<C.CypherCreateState>}

def create_missing_parameter():
  {==}

law create_property_expression_requires_map:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_literal{A.int(1)}}, None{}},
      Nil{}
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_type_error{"map", "integer"}} : R.CypherEval<C.CypherCreateState>}

def create_property_expression_requires_map():
  {==}

def pc_node_predicate(+predicate: A.CypherExpr) -> R.CypherEval<C.CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, Some{predicate}}, Nil{}}}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

def pc_relationship_predicate(+predicate: A.CypherExpr) -> R.CypherEval<C.CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, Nil{}, A.range_none{}, None{}, Some{predicate}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

law create_false_node_predicate_is_error:
  {pc_node_predicate(A.expr_literal{A.cypher_bool{False{}}}) == R.eval_error{R.runtime_transaction_error{"CREATE node predicate is not true"}} : R.CypherEval<C.CypherCreateState>}

def create_false_node_predicate_is_error():
  {==}

law create_null_node_predicate_is_error:
  {pc_node_predicate(A.expr_literal{A.cypher_null{}}) == R.eval_error{R.runtime_transaction_error{"CREATE node predicate is not true"}} : R.CypherEval<C.CypherCreateState>}

def create_null_node_predicate_is_error():
  {==}

law create_non_boolean_node_predicate_is_error:
  {pc_node_predicate(A.expr_literal{A.int(1)}) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<C.CypherCreateState>}

def create_non_boolean_node_predicate_is_error():
  {==}

law create_false_relationship_predicate_is_error:
  {pc_relationship_predicate(A.expr_literal{A.cypher_bool{False{}}}) == R.eval_error{R.runtime_transaction_error{"CREATE relationship predicate is not true"}} : R.CypherEval<C.CypherCreateState>}

def create_false_relationship_predicate_is_error():
  {==}

def pc_bound_wrong_type() -> R.CypherEval<C.CypherCreateState>:
  pc_run(pc_single("a"), R.empty_database(), [R.cypher_binding{"a", A.int(1)}], Nil{}, 0)

def pc_bound_missing_database_node() -> R.CypherEval<C.CypherCreateState>:
  pc_run(pc_single("a"), R.empty_database(), [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}], Nil{}, 0)

def pc_bound_label_mismatch() -> R.CypherEval<C.CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, ["Missing"], None{}, None{}}, Nil{}}}]},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}],
    Nil{},
    0
  )

def pc_bound_property_mismatch() -> R.CypherEval<C.CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Wrong"}}}]}}, None{}},
      Nil{}
    }}]},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}],
    Nil{},
    0
  )

law create_bound_endpoint_requires_node_value:
  {pc_bound_wrong_type() == R.eval_error{R.runtime_type_error{"node", "integer"}} : R.CypherEval<C.CypherCreateState>}

def create_bound_endpoint_requires_node_value():
  {==}

law create_bound_endpoint_must_exist_in_database:
  {pc_bound_missing_database_node() == R.eval_error{R.runtime_missing_graph_entity{"node", "a"}} : R.CypherEval<C.CypherCreateState>}

def create_bound_endpoint_must_exist_in_database():
  {==}

law create_rejects_bound_endpoint_labels:
  {pc_bound_label_mismatch() == R.eval_error{R.runtime_variable_bound{"a"}} : R.CypherEval<C.CypherCreateState>}

def create_rejects_bound_endpoint_labels():
  {==}

law create_rejects_bound_endpoint_properties:
  {pc_bound_property_mismatch() == R.eval_error{R.runtime_variable_bound{"a"}} : R.CypherEval<C.CypherCreateState>}

def create_rejects_bound_endpoint_properties():
  {==}

law create_rejects_bound_relationship_variable:
  {pc_run(
    pc_edge_pattern(A.direction_right{}, A.range_none{}),
    R.cypher_database{[E.sample_runtime_node(), pc_existing_b()], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}},
      R.cypher_binding{"b", A.cypher_node{pc_existing_b()}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"old", "OLD", "a", "b", Nil{}}}},
    ],
    Nil{},
    0
  ) == R.eval_error{R.runtime_variable_bound{"r"}} : R.CypherEval<C.CypherCreateState>}

def create_rejects_bound_relationship_variable():
  {==}

law create_rejects_multiple_relationship_types:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS", "LIKES"], A.range_none{}, None{}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_parse_error{"CREATE requires at most one relationship type", 0}} : R.CypherEval<C.CypherCreateState>}

def create_rejects_multiple_relationship_types():
  {==}

law create_zero_fuel_is_error:
  {pc_run_fuel(A.cypher_pattern{Nil{}}, R.empty_database(), Nil{}, Nil{}, 0n, 0) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<C.CypherCreateState>}

def create_zero_fuel_is_error():
  {==}

law create_insufficient_task_fuel_is_error:
  {pc_run_fuel(pc_single("a"), R.empty_database(), Nil{}, Nil{}, 1n, 0) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<C.CypherCreateState>}

def create_insufficient_task_fuel_is_error():
  {==}

law create_insufficient_expression_fuel_is_error:
  {pc_run_fuel(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_literal{A.int(1)}}]}}, None{}},
      Nil{}
    }}]},
    R.empty_database(), Nil{}, Nil{}, 2n, 0
  ) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<C.CypherCreateState>}

def create_insufficient_expression_fuel_is_error():
  {==}
