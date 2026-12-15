import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE

# The laws of PatternEval.bend.

# --- Closed conformance fixtures and laws -----------------------------------

def fixture_match(
  pattern: A.CypherPattern,
  db: R.CypherDatabase
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  PE.match_pattern(pattern, db, Nil{}, Nil{}, 256n)

def fixture_right(
  variable: Maybe<&2, String>,
  kinds: List<&2, String>,
  range: A.CypherRange,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>
) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{A.direction_right{}, variable, kinds, range, properties, predicate}

def fixture_any(variable: Maybe<&2, String>, range: A.CypherRange) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{A.direction_none{}, variable, Nil{}, range, None{}, None{}}

def line_a() -> A.CypherNodeValue:
  A.cypher_node_value{"a", ["Start"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(36)}]}

def line_b() -> A.CypherNodeValue:
  A.cypher_node_value{"b", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Bob"}}, A.cypher_map_entry{"age", A.int(24)}]}

def line_c() -> A.CypherNodeValue:
  A.cypher_node_value{"c", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Cid"}}, A.cypher_map_entry{"age", A.int(40)}]}

def line_r() -> A.CypherRelationshipValue:
  A.cypher_relationship_value{"r", "KNOWS", "a", "b", [A.cypher_map_entry{"active", A.cypher_bool{True{}}}, A.cypher_map_entry{"since", A.int(2020)}]}

def line_s() -> A.CypherRelationshipValue:
  A.cypher_relationship_value{"s", "KNOWS", "b", "c", [A.cypher_map_entry{"active", A.cypher_bool{True{}}}, A.cypher_map_entry{"since", A.int(2021)}]}

def line_database() -> R.CypherDatabase:
  R.cypher_database{[line_a(), line_b(), line_c()], [line_r(), line_s()]}

def single_edge_database() -> R.CypherDatabase:
  R.cypher_database{[line_a(), line_b()], [line_r()]}

def self_loop_database() -> R.CypherDatabase:
  R.cypher_database{[line_a()], [A.cypher_relationship_value{"loop", "KNOWS", "a", "a", Nil{}}]}

def start_node() -> A.CypherNodePattern:
  A.cypher_node_pattern{Some{"a"}, ["Start"], None{}, None{}}

def person_node(variable: String) -> A.CypherNodePattern:
  A.cypher_node_pattern{Some{variable}, ["Person"], None{}, None{}}

def any_node(variable: String) -> A.CypherNodePattern:
  A.cypher_node_pattern{Some{variable}, Nil{}, None{}, None{}}

law empty_pattern_preserves_environment:
  {PE.match_pattern(
    A.cypher_pattern{Nil{}},
    R.empty_database(),
    [R.cypher_binding{"x", A.int(7)}],
    Nil{},
    8n
  ) == R.eval_ok{[[R.cypher_binding{"x", A.int(7)}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def empty_pattern_preserves_environment():
  {==}

law empty_database_has_no_node_matches:
  {fixture_match(A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{any_node("a"), Nil{}}}]}, R.empty_database()) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def empty_database_has_no_node_matches():
  {==}

law node_labels_properties_and_predicates:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{
        Some{"a"},
        ["Person", "Active"],
        Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Ada"}}}]}},
        Some{A.expr_binary{A.binary_gt{}, A.expr_property{A.expr_variable{"a"}, "age"}, A.expr_literal{A.int(30)}}}
      },
      Nil{}
    }}]},
    R.cypher_database{
      [
        A.cypher_node_value{"good", ["Person", "Active"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(36)}]},
        A.cypher_node_value{"young", ["Person", "Active"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(20)}]},
        A.cypher_node_value{"company", ["Company", "Active"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(36)}]},
      ],
      Nil{}
    }
  ) == R.eval_ok{[[
    R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"good", ["Person", "Active"], [A.cypher_map_entry{"name", A.cypher_string{"Ada"}}, A.cypher_map_entry{"age", A.int(36)}]}}},
  ]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def node_labels_properties_and_predicates():
  {==}

law property_patterns_use_parameters:
  {PE.match_pattern(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_parameter{"wanted"}}]}}, None{}},
      Nil{}
    }}]},
    single_edge_database(),
    Nil{},
    [R.cypher_binding{"wanted", A.cypher_string{"Ada"}}],
    128n
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def property_patterns_use_parameters():
  {==}

law missing_property_does_not_match_null:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"missing", A.expr_literal{A.cypher_null{}}}]}}, None{}},
      Nil{}
    }}]},
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}}
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def missing_property_does_not_match_null():
  {==}

law right_relationship_binds_variables:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}), person_node("b")}]}}]},
    single_edge_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_relationship{line_r()}}, R.cypher_binding{"b", A.cypher_node{line_b()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def right_relationship_binds_variables():
  {==}

law left_relationship_traverses_backwards:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{person_node("b"), [A.cypher_relationship_segment{A.cypher_relationship_pattern{A.direction_left{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}}, start_node()}]}}]},
    single_edge_database()
  ) == R.eval_ok{[[R.cypher_binding{"b", A.cypher_node{line_b()}}, R.cypher_binding{"r", A.cypher_relationship{line_r()}}, R.cypher_binding{"a", A.cypher_node{line_a()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def left_relationship_traverses_backwards():
  {==}

law bidirectional_relationship_traverses_backwards:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{person_node("b"), [A.cypher_relationship_segment{A.cypher_relationship_pattern{A.direction_both{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}}, start_node()}]}}]},
    single_edge_database()
  ) == R.eval_ok{[[R.cypher_binding{"b", A.cypher_node{line_b()}}, R.cypher_binding{"r", A.cypher_relationship{line_r()}}, R.cypher_binding{"a", A.cypher_node{line_a()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def bidirectional_relationship_traverses_backwards():
  {==}

law undirected_relationship_traverses_backwards:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{person_node("b"), [A.cypher_relationship_segment{A.cypher_relationship_pattern{A.direction_none{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}}, start_node()}]}}]},
    single_edge_database()
  ) == R.eval_ok{[[R.cypher_binding{"b", A.cypher_node{line_b()}}, R.cypher_binding{"r", A.cypher_relationship{line_r()}}, R.cypher_binding{"a", A.cypher_node{line_a()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def undirected_relationship_traverses_backwards():
  {==}

law wrong_relationship_direction_has_no_match:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{A.cypher_relationship_pattern{A.direction_left{}, None{}, Nil{}, A.range_none{}, None{}, None{}}, person_node("b")}]}}]},
    single_edge_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def wrong_relationship_direction_has_no_match():
  {==}

law comma_separated_parts_are_joined:
  {fixture_match(
    A.cypher_pattern{[
      A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}}, Nil{}}},
      A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"b"}, ["Company"], None{}, None{}}, Nil{}}},
    ]},
    R.cypher_database{
      [A.cypher_node_value{"a", ["Person"], Nil{}}, A.cypher_node_value{"b", ["Company"], Nil{}}],
      Nil{}
    }
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", ["Person"], Nil{}}}}, R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"b", ["Company"], Nil{}}}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def comma_separated_parts_are_joined():
  {==}

law repeated_node_variable_requires_consistency:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(None{}, ["KNOWS"], A.range_none{}, None{}, None{}), any_node("a")}]}}]},
    single_edge_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_node_variable_requires_consistency():
  {==}

law repeated_node_variable_accepts_self_loop:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(None{}, ["KNOWS"], A.range_none{}, None{}, None{}), any_node("a")}]}}]},
    self_loop_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_node_variable_accepts_self_loop():
  {==}

law repeated_relationship_variable_requires_consistency:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      start_node(),
      [
        A.cypher_relationship_segment{fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), person_node("b")},
        A.cypher_relationship_segment{fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), person_node("c")},
      ]
    }}]},
    line_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_relationship_variable_requires_consistency():
  {==}

# Relationship uniqueness: one match never uses a relationship twice, so a
# relationship variable repeated in one pattern matches nothing (the TCK makes
# it a compile-time RelationshipUniquenessViolation, Match3 [29]).
law repeated_relationship_variable_never_matches:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      start_node(),
      [
        A.cypher_relationship_segment{fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), any_node("a")},
        A.cypher_relationship_segment{fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), any_node("a")},
      ]
    }}]},
    self_loop_database()
  ) == R.eval_ok{[]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_relationship_variable_never_matches():
  {==}

law incoming_environment_is_a_consistency_constraint:
  {PE.match_pattern(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{any_node("a"), Nil{}}}]},
    single_edge_database(),
    [R.cypher_binding{"a", A.cypher_node{line_b()}}],
    Nil{},
    128n
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_b()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def incoming_environment_is_a_consistency_constraint():
  {==}

law incoming_environment_mismatch_has_no_match:
  {PE.match_pattern(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{any_node("a"), Nil{}}}]},
    R.cypher_database{[line_a()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{line_b()}}],
    Nil{},
    128n
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def incoming_environment_mismatch_has_no_match():
  {==}

law named_pattern_binds_cypher_path:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}), person_node("b")}]}}]},
    single_edge_database()
  ) == R.eval_ok{[[
    R.cypher_binding{"a", A.cypher_node{line_a()}},
    R.cypher_binding{"r", A.cypher_relationship{line_r()}},
    R.cypher_binding{"b", A.cypher_node{line_b()}},
    R.cypher_binding{"p", A.cypher_path{[A.cypher_node{line_a()}, A.cypher_relationship{line_r()}, A.cypher_node{line_b()}]}},
  ]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def named_pattern_binds_cypher_path():
  {==}

law named_single_node_pattern_binds_path:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{start_node(), Nil{}}}]},
    R.cypher_database{[line_a()], Nil{}}
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"p", A.cypher_path{[A.cypher_node{line_a()}]}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def named_single_node_pattern_binds_path():
  {==}

law exact_zero_range_matches_start_node:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{0}, None{}, None{}), any_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{Nil{}}}, R.cypher_binding{"b", A.cypher_node{line_a()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def exact_zero_range_matches_start_node():
  {==}

law exact_one_range_binds_relationship_list:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{1}, None{}, None{}), person_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}]}}, R.cypher_binding{"b", A.cypher_node{line_b()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def exact_one_range_binds_relationship_list():
  {==}

law exact_two_range_follows_path:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{2}, None{}, None{}), person_node("c")}]}}]},
    line_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}}, R.cypher_binding{"c", A.cypher_node{line_c()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def exact_two_range_follows_path():
  {==}

law unbounded_star_starts_at_one:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_bounds{None{}, None{}}, None{}, None{}), any_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{[
    [R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}]}}, R.cypher_binding{"b", A.cypher_node{line_b()}}]
    [R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}}, R.cypher_binding{"b", A.cypher_node{line_c()}}]
  ]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def unbounded_star_starts_at_one():
  {==}

law bounded_star_respects_minimum_and_maximum:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_bounds{Some{1}, Some{2}}, None{}, None{}), any_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{[
    [R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}]}}, R.cypher_binding{"b", A.cypher_node{line_b()}}]
    [R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}}, R.cypher_binding{"b", A.cypher_node{line_c()}}]
  ]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def bounded_star_respects_minimum_and_maximum():
  {==}

law upper_bounded_star_starts_at_one:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(None{}, ["KNOWS"], A.range_bounds{None{}, Some{1}}, None{}, None{}), any_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{[
    [R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"b", A.cypher_node{line_b()}}]
  ]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def upper_bounded_star_starts_at_one():
  {==}

law lower_bounded_star_skips_short_paths:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(None{}, ["KNOWS"], A.range_bounds{Some{2}, None{}}, None{}, None{}), any_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"b", A.cypher_node{line_c()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def lower_bounded_star_skips_short_paths():
  {==}

law reversed_range_has_no_match:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_any(None{}, A.range_bounds{Some{3}, Some{1}}), any_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def reversed_range_has_no_match():
  {==}

law variable_length_relationships_are_unique:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_any(None{}, A.range_exact{2}), any_node("a")}]}}]},
    single_edge_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def variable_length_relationships_are_unique():
  {==}

law undirected_self_loop_is_not_duplicated:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_any(None{}, A.range_exact{1}), any_node("b")}]}}]},
    self_loop_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"b", A.cypher_node{line_a()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def undirected_self_loop_is_not_duplicated():
  {==}

law relationship_kind_filter_has_no_exact_match:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(None{}, ["LIKES"], A.range_exact{1}, None{}, None{}), any_node("b")}]}}]},
    line_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def relationship_kind_filter_has_no_exact_match():
  {==}

law relationship_properties_and_predicates_filter_edges:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      start_node(),
      [A.cypher_relationship_segment{
        fixture_right(
          Some{"r"},
          ["KNOWS"],
          A.range_none{},
          Some{A.expr_map{[A.cypher_map_entry_expr{"since", A.expr_literal{A.int(2020)}}]}},
          Some{A.expr_property{A.expr_variable{"r"}, "active"}}
        ),
        person_node("b")
      }]
    }}]},
    R.cypher_database{
      [line_a(), line_b()],
      [
        A.cypher_relationship_value{"r1", "KNOWS", "a", "b", [A.cypher_map_entry{"since", A.int(2020)}, A.cypher_map_entry{"active", A.cypher_bool{True{}}}]},
        A.cypher_relationship_value{"r2", "KNOWS", "a", "b", [A.cypher_map_entry{"since", A.int(2020)}, A.cypher_map_entry{"active", A.cypher_bool{False{}}}]},
        A.cypher_relationship_value{"r3", "KNOWS", "a", "b", [A.cypher_map_entry{"since", A.int(2021)}, A.cypher_map_entry{"active", A.cypher_bool{True{}}}]},
      ]
    }
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r1", "KNOWS", "a", "b", [A.cypher_map_entry{"since", A.int(2020)}, A.cypher_map_entry{"active", A.cypher_bool{True{}}}]}}}, R.cypher_binding{"b", A.cypher_node{line_b()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def relationship_properties_and_predicates_filter_edges():
  {==}

law variable_length_properties_and_predicates_apply_to_every_edge:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      start_node(),
      [A.cypher_relationship_segment{
        fixture_right(
          Some{"r"},
          ["KNOWS"],
          A.range_exact{2},
          Some{A.expr_map{[A.cypher_map_entry_expr{"active", A.expr_literal{A.cypher_bool{True{}}}}]}},
          Some{A.expr_property{A.expr_variable{"r"}, "active"}}
        ),
        person_node("c")
      }]
    }}]},
    line_database()
  ) == R.eval_ok{[[R.cypher_binding{"a", A.cypher_node{line_a()}}, R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}}, R.cypher_binding{"c", A.cypher_node{line_c()}}]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def variable_length_properties_and_predicates_apply_to_every_edge():
  {==}

law named_variable_length_pattern_binds_complete_path:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{2}, None{}, None{}), person_node("c")}]}}]},
    line_database()
  ) == R.eval_ok{[[
    R.cypher_binding{"a", A.cypher_node{line_a()}},
    R.cypher_binding{"r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}},
    R.cypher_binding{"c", A.cypher_node{line_c()}},
    R.cypher_binding{"p", A.cypher_path{[A.cypher_node{line_a()}, A.cypher_relationship{line_r()}, A.cypher_node{line_b()}, A.cypher_relationship{line_s()}, A.cypher_node{line_c()}]}},
  ]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def named_variable_length_pattern_binds_complete_path():
  {==}

law null_predicate_has_no_match:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, Some{A.expr_property{A.expr_variable{"a"}, "missing"}}}, Nil{}}}]},
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}}
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def null_predicate_has_no_match():
  {==}

law non_boolean_predicate_is_an_error:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, Some{A.expr_literal{A.int(1)}}}, Nil{}}}]},
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}}
  ) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def non_boolean_predicate_is_an_error():
  {==}

law non_map_property_pattern_is_an_error:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_literal{A.int(1)}}, None{}}, Nil{}}}]},
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}}
  ) == R.eval_error{R.runtime_type_error{"map", "integer"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def non_map_property_pattern_is_an_error():
  {==}

law unbound_predicate_variable_is_an_error:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, Some{A.expr_variable{"missing"}}}, Nil{}}}]},
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}}
  ) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def unbound_predicate_variable_is_an_error():
  {==}

law missing_pattern_parameter_is_an_error:
  {PE.match_pattern(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_parameter{"missing"}}]}}, None{}}, Nil{}}}]},
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}},
    Nil{},
    Nil{},
    128n
  ) == R.eval_error{R.runtime_missing_parameter{"missing"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def missing_pattern_parameter_is_an_error():
  {==}

law zero_fuel_is_an_error:
  {PE.match_pattern(A.cypher_pattern{Nil{}}, R.empty_database(), Nil{}, Nil{}, 0n) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def zero_fuel_is_an_error():
  {==}

law insufficient_fuel_is_an_error:
  {PE.match_pattern(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{any_node("a"), Nil{}}}]},
    R.cypher_database{[line_a()], Nil{}},
    Nil{},
    Nil{},
    1n
  ) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def insufficient_fuel_is_an_error():
  {==}

law dangling_relationship_endpoint_is_an_error:
  {fixture_match(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{start_node(), [A.cypher_relationship_segment{fixture_right(None{}, Nil{}, A.range_none{}, None{}, None{}), any_node("b")}]}}]},
    R.cypher_database{[line_a()], [A.cypher_relationship_value{"r", "KNOWS", "a", "missing", Nil{}}]}
  ) == R.eval_error{R.runtime_missing_graph_entity{"node", "missing"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def dangling_relationship_endpoint_is_an_error():
  {==}

def shortest_law_node(id: String) -> A.CypherValue:
  A.cypher_node{A.cypher_node_value{id, Nil{}, Nil{}}}

def shortest_law_rel(id: String, start: String, end: String) -> A.CypherValue:
  A.cypher_relationship{A.cypher_relationship_value{id, "R", start, end, Nil{}}}

def shortest_law_rows() -> List<&2, List<&2, R.CypherBinding>>:
  [
    [R.cypher_binding{"p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r1", "a", "b"), shortest_law_node("b"), shortest_law_rel("r2", "b", "c"), shortest_law_node("c")]}}],
    [R.cypher_binding{"p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r3", "a", "c"), shortest_law_node("c")]}}],
    [R.cypher_binding{"p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r4", "a", "c"), shortest_law_node("c")]}}],
    [R.cypher_binding{"p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r5", "a", "d"), shortest_law_node("d"), shortest_law_rel("r6", "d", "b"), shortest_law_node("b")]}}]
  ]

def shortest_law_pattern(all: Bool) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_shortest{Some{"p"}, all, A.cypher_pattern_chain{A.cypher_node_pattern{None{}, Nil{}, None{}, None{}}, Nil{}}}]}

# per pair of ends: the first least path (shortestPath) or every least path (allShortestPaths)
law keep_shortest_per_ends:
  {[
    List.length(&2, List<&2, R.CypherBinding>, PE.keep_shortest(shortest_law_pattern(False{}), shortest_law_rows())),
    List.length(&2, List<&2, R.CypherBinding>, PE.keep_shortest(shortest_law_pattern(True{}), shortest_law_rows()))
  ] == [2n, 3n] : List<&2, Nat>}

def keep_shortest_per_ends():
  {==}
