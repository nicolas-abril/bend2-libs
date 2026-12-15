import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./GraphUpdate.bend as G
import ./BasicUpdateEval.bend as B

# The laws of BasicUpdateEval.bend.

def sample_update_state() -> B.CypherUpdateState:
  B.cypher_update_state{
    R.cypher_database{
      [A.cypher_node_value{
        "a",
        ["Person"],
        [A.cypher_map_entry{"age", A.int(20)}],
      }],
      Nil{},
    },
    [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
      "a",
      ["Person"],
      [A.cypher_map_entry{"age", A.int(20)}],
    }}}]],
  }

law set_property_updates_graph:
  {B.apply_set_clause(
    [A.set_property{
      A.expr_property{A.expr_variable{"a"}, "age"},
      A.expr_literal{A.int(21)},
    }],
    sample_update_state(),
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{
      R.cypher_database{
        [A.cypher_node_value{
          "a",
          ["Person"],
          [A.cypher_map_entry{"age", A.int(21)}],
        }],
        Nil{},
      },
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "a",
        ["Person"],
        [A.cypher_map_entry{"age", A.int(21)}],
      }}}]],
    }
  } : R.CypherEval<B.CypherUpdateState>}

def set_property_updates_graph():
  {==}

law set_variable_updates_environment:
  {B.apply_set_clause(
    [A.set_variable{"x", A.expr_literal{A.int(9)}}],
    B.cypher_update_state{R.empty_database(), [Nil{}]},
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{R.empty_database(), [[R.cypher_binding{"x", A.int(9)}]]}
  } : R.CypherEval<B.CypherUpdateState>}

def set_variable_updates_environment():
  {==}

law remove_property_updates_graph:
  {B.apply_remove_clause(
    [A.remove_property{A.expr_property{A.expr_variable{"a"}, "age"}}],
    sample_update_state(),
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{
      R.cypher_database{[A.cypher_node_value{"a", ["Person"], Nil{}}], Nil{}},
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "a",
        ["Person"],
        Nil{},
      }}}]],
    }
  } : R.CypherEval<B.CypherUpdateState>}

def remove_property_updates_graph():
  {==}

law delete_removes_node:
  {B.apply_delete_clause(
    False{},
    [A.expr_variable{"a"}],
    sample_update_state(),
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{
      R.cypher_database{Nil{}, Nil{}},
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "deleted:a",
        ["Person"],
        [A.cypher_map_entry{"age", A.int(20)}],
      }}}]],
    }
  } : R.CypherEval<B.CypherUpdateState>}

def delete_removes_node():
  {==}

law delete_null_is_noop:
  {B.delete_value_row(
    A.cypher_null{},
    False{},
    R.cypher_database{Nil{}, Nil{}}
  ) == R.eval_ok{R.cypher_database{Nil{}, Nil{}}} : R.CypherEval<R.CypherDatabase>}

def delete_null_is_noop():
  {==}

law remove_null_is_noop:
  {B.apply_remove_clause(
    [A.remove_property{A.expr_property{A.expr_variable{"a"}, "num"}}],
    B.cypher_update_state{R.empty_database(), [[R.cypher_binding{"a", A.cypher_null{}}]]},
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{R.empty_database(), [[R.cypher_binding{"a", A.cypher_null{}}]]}
  } : R.CypherEval<B.CypherUpdateState>}

def remove_null_is_noop():
  {==}

law delete_single_row_removes_relationship:
  {B.apply_delete_clause(
    False{},
    [A.expr_variable{"r"}],
    B.cypher_update_state{
      R.cypher_database{
        Nil{},
        [
          A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}},
        ],
      },
      [[R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}}}}]],
    },
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{
      R.cypher_database{Nil{}, [A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}}]},
      [[R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r1", "R", "x", "y", Nil{}}}}]],
    }
  } : R.CypherEval<B.CypherUpdateState>}

law delete_removes_every_matched_row:
  {B.apply_delete_clause(
    False{},
    [A.expr_variable{"r"}],
    B.cypher_update_state{
      R.cypher_database{
        Nil{},
        [
          A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}},
        ],
      },
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}}}}],
      ],
    },
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{
      R.cypher_database{Nil{}, Nil{}},
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r0", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r2", "R", "x", "y", Nil{}}}}],
      ],
    }
  } : R.CypherEval<B.CypherUpdateState>}

def delete_removes_every_matched_row():
  {==}

def delete_single_row_removes_relationship():
  {==}

law delete_two_rows_remove_both:
  {B.apply_delete_clause(
    False{},
    [A.expr_variable{"r"}],
    B.cypher_update_state{
      R.cypher_database{
        Nil{},
        [
          A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}},
        ],
      },
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}}}}],
      ],
    },
    Nil{},
    256n
  ) == R.eval_ok{
    B.cypher_update_state{
      R.cypher_database{Nil{}, [A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}}]},
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r2", "R", "x", "y", Nil{}}}}],
      ],
    }
  } : R.CypherEval<B.CypherUpdateState>}

def delete_two_rows_remove_both():
  {==}

law refresh_only_matching_entity_binding:
  {B.refresh_env_for_ref(
    B.cypher_entity_ref{"node", "a"},
    R.cypher_database{
      [
        A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.int(30)}]},
        A.cypher_node_value{"b", ["Person"], Nil{}},
      ],
      Nil{},
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.int(20)}]}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}},
    ]
  ) == [
    R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.int(30)}]}}},
    R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}},
  ] : List<&2, R.CypherBinding>}

def refresh_only_matching_entity_binding():
  {==}

law detach_delete_path_removes_all_entities:
  {B.delete_value_row(
    A.cypher_path{
      [
        A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}},
        A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}},
      ]
    },
    True{},
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, Nil{}}, A.cypher_node_value{"b", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}],
    }
  ) == R.eval_ok{R.cypher_database{Nil{}, Nil{}}} : R.CypherEval<R.CypherDatabase>}

def detach_delete_path_removes_all_entities():
  {==}

law dynamic_label_add_updates_graph:
  {B.apply_set_clause(
    [A.set_label_update{
      "a",
      A.label_operation_add{},
      A.expr_parameter{"labels"},
    }],
    sample_update_state(),
    [R.cypher_binding{"labels", A.cypher_list{[A.cypher_string{"Admin"}]}}],
    256n
  ) == R.eval_ok{
    B.cypher_update_state{
      R.cypher_database{
        [A.cypher_node_value{
          "a",
          ["Person", "Admin"],
          [A.cypher_map_entry{"age", A.int(20)}],
        }],
        Nil{},
      },
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "a",
        ["Person", "Admin"],
        [A.cypher_map_entry{"age", A.int(20)}],
      }}}]],
    }
  } : R.CypherEval<B.CypherUpdateState>}

def dynamic_label_add_updates_graph():
  {==}
