import Base
import ./Float64.bend as FL
import ./Temporal.bend as TM
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./PatternParser.bend as PP
import ./ExtendedParser.bend as E

# The laws of ExtendedParser.bend.

def parsed_extended_value(
  result: P.CypherParse<A.CypherExpr>
) -> Maybe<&2, A.CypherExpr>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

def relationship_pattern_fixture() -> A.CypherPattern:
  A.cypher_pattern{
    [A.pattern_part_anonymous{
      A.cypher_pattern_chain{
        A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
        [
          A.cypher_relationship_segment{
            A.cypher_relationship_pattern{
              A.direction_right{},
              None{},
              ["R"],
              A.range_none{},
              None{},
              None{},
            },
            A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
          },
        ],
      },
    }]
  }

# --- Laws --------------------------------------------------------------------

law parses_function_call:
  {E.parse_extended_expression_text("count(a)") == P.parse_ok{
    A.expr_function{
      "count",
      [A.expr_variable{"a"}],
      False{},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 8}],
      4,
      8,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_function_call():
  {==}

law parses_nested_function_call:
  {E.parse_extended_expression_text("f(g(a), [1, 2])") == P.parse_ok{
    A.expr_function{
      "f",
      [
        A.expr_function{
          "g",
          [A.expr_variable{"a"}],
          False{},
        },
        A.expr_list{
          [
            A.expr_literal{A.int(1)},
            A.expr_literal{A.int(2)},
          ],
        },
      ],
      False{},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 15}],
      13,
      15,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_nested_function_call():
  {==}

law parses_list_literal:
  {E.parse_extended_expression_text("[1,2]") == P.parse_ok{
    A.expr_list{
      [
        A.expr_literal{A.int(1)},
        A.expr_literal{A.int(2)},
      ]
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      5,
      5,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_list_literal():
  {==}

law parses_parenthesized_expression:
  {E.parse_extended_expression_text("(a + b) * c") == P.parse_ok{
    A.expr_binary{
      A.binary_mul{},
      A.expr_binary{
        A.binary_add{},
        A.expr_variable{"a"},
        A.expr_variable{"b"},
      },
      A.expr_variable{"c"},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 11}],
      7,
      11,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_parenthesized_expression():
  {==}

law float_atom_builds_float_literal:
  {E.float_atom_result(
    Some{FL.F64{1073217536, 0}},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 3}],
      0,
      3,
    }
  ) == P.parse_ok{
    A.expr_literal{A.cypher_float{FL.F64{1073217536, 0}}},
    P.cypher_parse_state{
      Nil{},
      1,
      3,
    },
  } : P.CypherParse<A.CypherExpr>}

def float_atom_builds_float_literal():
  {==}

law parses_map_literal:
  {parsed_extended_value(E.parse_extended_expression_text("{a: 1, b: 'x'}")) == Some{
    A.expr_map{
      [
        A.cypher_map_entry_expr{"a", A.expr_literal{A.int(1)}},
        A.cypher_map_entry_expr{"b", A.expr_literal{A.cypher_string{"x"}}},
      ]
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_map_literal():
  {==}

law parses_index_and_slice:
  {parsed_extended_value(E.parse_extended_expression_text("xs[1..3]")) == Some{
    A.expr_slice{
      A.expr_variable{"xs"},
      Some{A.expr_literal{A.int(1)}},
      Some{A.expr_literal{A.int(3)}},
      None{},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_index_and_slice():
  {==}

law parses_index_expression:
  {parsed_extended_value(E.parse_extended_expression_text("xs[i + 1]")) == Some{
    A.expr_index{
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_add{},
        A.expr_variable{"i"},
        A.expr_literal{A.int(1)},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_index_expression():
  {==}

law parses_case_expression:
  {parsed_extended_value(E.parse_extended_expression_text(
    "CASE WHEN a > 1 THEN 'yes' ELSE 'no' END"
  )) == Some{
    A.expr_case{
      None{},
      [
        A.cypher_case_branch{
          None{},
          A.expr_binary{
            A.binary_gt{},
            A.expr_variable{"a"},
            A.expr_literal{A.int(1)},
          },
          A.expr_literal{A.cypher_string{"yes"}},
        },
      ],
      Some{A.expr_literal{A.cypher_string{"no"}}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_case_expression():
  {==}

law parses_list_comprehension:
  {parsed_extended_value(E.parse_extended_expression_text(
    "[x IN xs WHERE x > 1 | x * 2]"
  )) == Some{
    A.expr_list_comprehension{
      "x",
      A.expr_variable{"xs"},
      Some{
        A.expr_binary{
          A.binary_gt{},
          A.expr_variable{"x"},
          A.expr_literal{A.int(1)},
        }
      },
      A.expr_binary{
        A.binary_mul{},
        A.expr_variable{"x"},
        A.expr_literal{A.int(2)},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_list_comprehension():
  {==}

law parses_distinct_function:
  {parsed_extended_value(E.parse_extended_expression_text("count(DISTINCT x)")) == Some{
    A.expr_function{"count", [A.expr_variable{"x"}], True{}}
  } : Maybe<&2, A.CypherExpr>}

def parses_distinct_function():
  {==}

law parses_count_star:
  {parsed_extended_value(E.parse_extended_expression_text("count(*)")) == Some{
    A.expr_count_star{}
  } : Maybe<&2, A.CypherExpr>}

def parses_count_star():
  {==}

law parses_string_predicate:
  {parsed_extended_value(E.parse_extended_expression_text("s STARTS WITH 'a'")) == Some{
    A.expr_binary{
      A.binary_starts_with{},
      A.expr_variable{"s"},
      A.expr_literal{A.cypher_string{"a"}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_string_predicate():
  {==}

law parses_is_not_null:
  {parsed_extended_value(E.parse_extended_expression_text("a IS NOT NULL")) == Some{
    A.expr_binary{
      A.binary_is_not_null{},
      A.expr_variable{"a"},
      A.expr_literal{A.cypher_null{}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_is_not_null():
  {==}

law not_binds_below_comparison:
  {parsed_extended_value(E.parse_extended_expression_text("NOT a = b")) == Some{
    A.expr_unary{
      A.unary_not{},
      A.expr_binary{
        A.binary_eq{},
        A.expr_variable{"a"},
        A.expr_variable{"b"},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def not_binds_below_comparison():
  {==}

# ^ is left-associative in Cypher (the TCK's Precedence2: 4 ^ (3 + 2) ^ 3 = 4 ^ 15)
law exponentiation_is_left_associative:
  {parsed_extended_value(E.parse_extended_expression_text("a ^ b ^ c")) == Some{
    A.expr_binary{
      A.binary_pow{},
      A.expr_binary{
        A.binary_pow{},
        A.expr_variable{"a"},
        A.expr_variable{"b"},
      },
      A.expr_variable{"c"},
    }
  } : Maybe<&2, A.CypherExpr>}

def exponentiation_is_left_associative():
  {==}

law parses_whereless_list_comprehension:
  {parsed_extended_value(E.parse_extended_expression_text(
    "[i IN [1, 2] | i * 2]"
  )) == Some{
    A.expr_list_comprehension{
      "i",
      A.expr_list{[A.expr_literal{A.int(1)}, A.expr_literal{A.int(2)}]},
      None{},
      A.expr_binary{
        A.binary_mul{},
        A.expr_variable{"i"},
        A.expr_literal{A.int(2)},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_whereless_list_comprehension():
  {==}

law parses_temporal_literal:
  {parsed_extended_value(E.parse_extended_expression_text(
    "DATE '2026-11-27'"
  )) == Some{
    A.expr_literal{A.cypher_date{A.cypher_ymd{2026, 11, 27}}}
  } : Maybe<&2, A.CypherExpr>}

def parses_temporal_literal():
  {==}

law parses_label_predicate:
  {parsed_extended_value(E.parse_extended_expression_text(
    "a:Person"
  )) == Some{
    A.expr_label_test{A.expr_variable{"a"}, "Person"}
  } : Maybe<&2, A.CypherExpr>}

def parses_label_predicate():
  {==}

law parses_temporal_call:
  {parsed_extended_value(E.parse_extended_expression_text(
    "date('2026-11-27')"
  )) == Some{
    A.expr_function{
      "date",
      [A.expr_literal{A.cypher_string{"2026-11-27"}}],
      False{},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_temporal_call():
  {==}

law parses_local_datetime_literal:
  {parsed_extended_value(E.parse_extended_expression_text(
    "LOCALDATETIME '2026-11-27T09:00:00'"
  )) == Some{
    A.expr_literal{A.cypher_local_datetime{A.cypher_ymd{2026, 11, 27}, A.cypher_hms{9, 0, 0, 0}}}
  } : Maybe<&2, A.CypherExpr>}

def parses_local_datetime_literal():
  {==}

law parses_all_quantifier:
  {parsed_extended_value(E.parse_extended_expression_text(
    "all(x IN xs WHERE x > 0)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_all{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_gt{},
        A.expr_variable{"x"},
        A.expr_literal{A.int(0)},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_all_quantifier():
  {==}

law parses_any_quantifier:
  {parsed_extended_value(E.parse_extended_expression_text(
    "any(x IN xs WHERE x = 1)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_any{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_eq{},
        A.expr_variable{"x"},
        A.expr_literal{A.int(1)},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_any_quantifier():
  {==}

law parses_none_quantifier:
  {parsed_extended_value(E.parse_extended_expression_text(
    "none(x IN xs WHERE x > 0)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_none{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_gt{},
        A.expr_variable{"x"},
        A.expr_literal{A.int(0)},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_none_quantifier():
  {==}

law parses_single_quantifier:
  {parsed_extended_value(E.parse_extended_expression_text(
    "single(x IN xs WHERE x = 1)"
  )) == Some{
    A.expr_quantifier{
      A.quantifier_single{},
      "x",
      A.expr_variable{"xs"},
      A.expr_binary{
        A.binary_eq{},
        A.expr_variable{"x"},
        A.expr_literal{A.int(1)},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_single_quantifier():
  {==}

law parses_byte_array_literal:
  {parsed_extended_value(E.parse_extended_expression_text("b'Hi'")) == Some{
    A.expr_literal{A.cypher_bytes{[72, 105]}}
  } : Maybe<&2, A.CypherExpr>}

def parses_byte_array_literal():
  {==}

law parses_pattern_expression:
  {parsed_extended_value(E.parse_extended_expression_text(
    "(a)-[:R]->(b)"
  )) == Some{A.expr_pattern{relationship_pattern_fixture()}} : Maybe<&2, A.CypherExpr>}

def parses_pattern_expression():
  {==}

law parses_exists_expression:
  {parsed_extended_value(E.parse_extended_expression_text(
    "EXISTS ((a)-[:R]->(b))"
  )) == Some{A.expr_exists{relationship_pattern_fixture()}} : Maybe<&2, A.CypherExpr>}

def parses_exists_expression():
  {==}

law parses_pattern_comprehension:
  {parsed_extended_value(E.parse_extended_expression_text(
    "[(a)-[:R]->(b) | a]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      relationship_pattern_fixture(),
      None{},
      A.expr_variable{"a"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension():
  {==}

law parses_extended_pattern_comprehension:
  {parsed_extended_value(E.parse_extended_expression_text(
    "[(a)-[:R]->(b) WHERE size(b.name) > 0 | {item: a, ok: true}]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      relationship_pattern_fixture(),
      Some{
        A.expr_binary{
          A.binary_gt{},
          A.expr_function{
            "size",
            [A.expr_property{A.expr_variable{"b"}, "name"}],
            False{},
          },
          A.expr_literal{A.int(0)},
        }
      },
      A.expr_map{
        [
          A.cypher_map_entry_expr{"item", A.expr_variable{"a"}},
          A.cypher_map_entry_expr{"ok", A.expr_literal{A.cypher_bool{True{}}}},
        ]
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_extended_pattern_comprehension():
  {==}

# --- Core expression laws ------------------------------------------------------

law parses_wide_integer_literal:
  {E.parse_extended_expression_text("9223372036854775807") == P.parse_ok{
    A.expr_literal{A.i64(2147483647, 4294967295)},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 19}],
      1,
      19,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_wide_integer_literal():
  {==}

law parses_minimum_integer_literal:
  {E.parse_extended_expression_text("-9223372036854775808") == P.parse_ok{
    A.expr_literal{A.i64(2147483648, 0)},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 20}],
      2,
      20,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_minimum_integer_literal():
  {==}

law rejects_integer_literal_overflow:
  {E.parse_extended_expression_text("9223372036854775808") == P.parse_error{"invalid integer literal", 0} : P.CypherParse<A.CypherExpr>}

def rejects_integer_literal_overflow():
  {==}

law parses_integer_literal:
  {E.parse_extended_expression_text("42") == P.parse_ok{
    A.expr_literal{A.int(42)},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 2}],
      1,
      2,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_integer_literal():
  {==}

law parses_property_expression:
  {E.parse_extended_expression_text("a.name") == P.parse_ok{
    A.expr_property{A.expr_variable{"a"}, "name"},
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 6}],
      3,
      6,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_property_expression():
  {==}

law parses_binary_precedence:
  {E.parse_extended_expression_text("a+b*c") == P.parse_ok{
    A.expr_binary{
      A.binary_add{},
      A.expr_variable{"a"},
      A.expr_binary{
        A.binary_mul{},
        A.expr_variable{"b"},
        A.expr_variable{"c"},
      },
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      5,
      5,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_binary_precedence():
  {==}

law parses_unary_expression:
  {E.parse_extended_expression_text("NOT a") == P.parse_ok{
    A.expr_unary{
      A.unary_not{},
      A.expr_variable{"a"},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 5}],
      2,
      5,
    },
  } : P.CypherParse<A.CypherExpr>}

def parses_unary_expression():
  {==}

law rejects_incomplete_expression:
  {E.parse_extended_expression_text("a +") == P.parse_error{"expected expression", 3} : P.CypherParse<A.CypherExpr>}

def rejects_incomplete_expression():
  {==}
