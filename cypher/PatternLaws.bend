import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./ExtendedParser.bend as E

# Laws of the graph-pattern grammar (PatternParser, driven by ExtendedParser):
# patterns, pattern expressions, EXISTS (...) and pattern comprehensions.

def parsed_value(
  A: Data,
  result: P.CypherParse<A>
) -> Maybe<&2, A>:
  match result:
    case P.parse_ok{value, _}:
      Some{value}
    case P.parse_error{_, _}:
      None{}

def pattern_end(
  token: T.CypherToken,
  pattern: A.CypherPattern,
  +state: P.CypherParseState
) -> P.CypherParse<A.CypherPattern>:
  match token:
    case T.cypher_token{T.token_eof{}, _, _}:
      P.parse_ok{pattern, state}
    case _:
      P.parse_error{"unexpected token after pattern expression", P.current_offset(state)}

def parse_pattern_lex(
  result: L.CypherLexResult,
  +text: String
) -> P.CypherParse<A.CypherPattern>:
  match result:
    case L.lex_error{message, offset}:
      P.parse_error{message, offset}
    case L.lex_ok{tokens}:
      +state : P.CypherParseState = P.cypher_parse_state{tokens, 0, U32.from_nat(String.length(text))}
      P.parse_bind(
        A.CypherPattern,
        A.CypherPattern,
        E.parse_pattern(state),
        pattern => +next_state =>
          pattern_end(P.peek_token(next_state), pattern, next_state)
      )

# a whole text as a pattern
def parse_pattern_expr_text(+text: String) -> P.CypherParse<A.CypherPattern>:
  parse_pattern_lex(L.lex(text), text)

# a whole text as an expression
def parse_exists_expr_text(+text: String) -> P.CypherParse<A.CypherExpr>:
  E.parse_extended_expression_text(text)

def parse_pattern_comprehension_expr_text(+text: String) -> P.CypherParse<A.CypherExpr>:
  E.parse_extended_expression_text(text)

# --- Small AST fixtures -------------------------------------------------------

def plain_node(variable: Maybe<&2, String>) -> A.CypherNodePattern:
  A.cypher_node_pattern{variable, Nil{}, None{}, None{}}

def plain_relationship(
  direction: A.CypherDirection,
  kinds: List<&2, String>
) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{
    direction,
    None{},
    kinds,
    A.range_none{},
    None{},
    None{},
  }

def plain_segment(
  relationship: A.CypherRelationshipPattern,
  node: A.CypherNodePattern
) -> A.CypherRelationshipSegment:
  A.cypher_relationship_segment{relationship, node}

def plain_chain(
  start: A.CypherNodePattern,
  segments: List<&2, A.CypherRelationshipSegment>
) -> A.CypherPatternChain:
  A.cypher_pattern_chain{start, segments}

def one_segment_pattern(
  start: Maybe<&2, String>,
  relationship: A.CypherRelationshipPattern,
  end: Maybe<&2, String>
) -> A.CypherPattern:
  A.cypher_pattern{
    [
      A.pattern_part_anonymous{
        plain_chain(plain_node(start), [plain_segment(relationship, plain_node(end))])
      }
    ]
  }

# --- Pattern-expression laws -------------------------------------------------

law parses_single_node_variable:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)")) == Some{
    A.cypher_pattern{[A.pattern_part_anonymous{plain_chain(plain_node(Some{"a"}), Nil{})}]}
  } : Maybe<&2, A.CypherPattern>}

def parses_single_node_variable():
  {==}

law parses_anonymous_node:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("()")) == Some{
    A.cypher_pattern{[A.pattern_part_anonymous{plain_chain(plain_node(None{}), Nil{})}]}
  } : Maybe<&2, A.CypherPattern>}

def parses_anonymous_node():
  {==}

law parses_node_label_list:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a:Person:Actor)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(A.cypher_node_pattern{Some{"a"}, ["Person", "Actor"], None{}, None{}}, Nil{})
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_label_list():
  {==}

law parses_escaped_node_identifier:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(`a b`:Person)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(A.cypher_node_pattern{Some{"a b"}, ["Person"], None{}, None{}}, Nil{})
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_escaped_node_identifier():
  {==}

law parses_node_map_properties:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text(
    "(a:Person {name: 'Ada', age: 36})"
  )) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              ["Person"],
              Some{
                A.expr_map{
                  [
                    A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Ada"}}},
                    A.cypher_map_entry_expr{"age", A.expr_literal{A.cypher_integer{36}}},
                  ]
                }
              },
              None{},
            },
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_map_properties():
  {==}

law parses_empty_node_map:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a {})")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{Nil{}}}, None{}},
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_empty_node_map():
  {==}

law parses_node_where_predicate:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a WHERE a.age >= 18)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              Nil{},
              None{},
              Some{
                A.expr_binary{
                  A.binary_ge{},
                  A.expr_property{A.expr_variable{"a"}, "age"},
                  A.expr_literal{A.cypher_integer{18}},
                }
              },
            },
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_where_predicate():
  {==}

law parses_node_properties_and_where:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text(
    "(a {active: true} WHERE a.age > 20)"
  )) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              Nil{},
              Some{
                A.expr_map{
                  [A.cypher_map_entry_expr{"active", A.expr_literal{A.cypher_bool{True{}}}}]
                }
              },
              Some{
                A.expr_binary{
                  A.binary_gt{},
                  A.expr_property{A.expr_variable{"a"}, "age"},
                  A.expr_literal{A.cypher_integer{20}},
                }
              },
            },
            Nil{},
          }
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_node_properties_and_where():
  {==}

law parses_right_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R]->(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_right_relationship():
  {==}

law parses_left_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)<-[:R]-(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_left{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_left_relationship():
  {==}

law parses_undirected_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R]-(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_none{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_undirected_relationship():
  {==}

law parses_bidirectional_relationship:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)<-[:R]->(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_both{}, ["R"]), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bidirectional_relationship():
  {==}

law parses_relationship_variable_and_kinds:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[r:R:S]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        Some{"r"},
        ["R", "S"],
        A.range_none{},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_relationship_variable_and_kinds():
  {==}

law parses_unbounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{None{}, None{}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_unbounded_relationship_range():
  {==}

law parses_exact_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*2]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_exact{2},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_exact_relationship_range():
  {==}

law parses_bounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*1..3]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{Some{1}, Some{3}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_bounded_relationship_range():
  {==}

law parses_lower_bounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*2..]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{Some{2}, None{}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_lower_bounded_relationship_range():
  {==}

law parses_upper_bounded_relationship_range:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R*..3]->(b)")) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_right{},
        None{},
        ["R"],
        A.range_bounds{None{}, Some{3}},
        None{},
        None{},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_upper_bounded_relationship_range():
  {==}

law parses_relationship_properties_and_predicate:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text(
    "(a)-[r:R*1..3 {since: 2020} WHERE r.active]-(b)"
  )) == Some{
    one_segment_pattern(
      Some{"a"},
      A.cypher_relationship_pattern{
        A.direction_none{},
        Some{"r"},
        ["R"],
        A.range_bounds{Some{1}, Some{3}},
        Some{
          A.expr_map{
            [A.cypher_map_entry_expr{"since", A.expr_literal{A.cypher_integer{2020}}}]
          }
        },
        Some{A.expr_property{A.expr_variable{"r"}, "active"}},
      },
      Some{"b"}
    )
  } : Maybe<&2, A.CypherPattern>}

def parses_relationship_properties_and_predicate():
  {==}

law parses_multisegment_chain:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-[:R]->(b)<-[:S]-(c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(
            plain_node(Some{"a"}),
            [
              plain_segment(plain_relationship(A.direction_right{}, ["R"]), plain_node(Some{"b"})),
              plain_segment(plain_relationship(A.direction_left{}, ["S"]), plain_node(Some{"c"})),
            ]
          )
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_multisegment_chain():
  {==}

law parses_bare_right_arrow:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)-->(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, Nil{}), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bare_right_arrow():
  {==}

law parses_bare_left_arrow:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)<--(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_left{}, Nil{}), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bare_left_arrow():
  {==}

law parses_bare_undirected_arrow:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)--(b)")) == Some{
    one_segment_pattern(Some{"a"}, plain_relationship(A.direction_none{}, Nil{}), Some{"b"})
  } : Maybe<&2, A.CypherPattern>}

def parses_bare_undirected_arrow():
  {==}

law parses_short_bare_arrows:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a)->(b)<-(c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{
          plain_chain(
            plain_node(Some{"a"}),
            [
              plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"})),
              plain_segment(plain_relationship(A.direction_left{}, Nil{}), plain_node(Some{"c"})),
            ]
          )
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_short_bare_arrows():
  {==}

law parses_named_pattern_part:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("p = (a)-->(b)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_named{
          "p",
          plain_chain(
            plain_node(Some{"a"}),
            [plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"}))]
          ),
        }
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_named_pattern_part():
  {==}

law parses_comma_separated_patterns:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("(a), (b), (c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"a"}), Nil{})},
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"b"}), Nil{})},
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"c"}), Nil{})},
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_comma_separated_patterns():
  {==}

law parses_mixed_named_and_anonymous_patterns:
  {parsed_value(A.CypherPattern, parse_pattern_expr_text("p = (a)-->(b), (c)")) == Some{
    A.cypher_pattern{
      [
        A.pattern_part_named{
          "p",
          plain_chain(
            plain_node(Some{"a"}),
            [plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"}))]
          ),
        },
        A.pattern_part_anonymous{plain_chain(plain_node(Some{"c"}), Nil{})},
      ]
    }
  } : Maybe<&2, A.CypherPattern>}

def parses_mixed_named_and_anonymous_patterns():
  {==}

# --- Malformed pattern-expression laws ---------------------------------------

law rejects_empty_pattern:
  {parse_pattern_expr_text("") == P.parse_error{"expected symbol", 0} : P.CypherParse<A.CypherPattern>}

def rejects_empty_pattern():
  {==}

law rejects_unclosed_node:
  {parse_pattern_expr_text("(a") == P.parse_error{"expected symbol", 2} : P.CypherParse<A.CypherPattern>}

def rejects_unclosed_node():
  {==}

law rejects_dangling_label_colon:
  {parse_pattern_expr_text("(a:)") == P.parse_error{"expected identifier", 3} : P.CypherParse<A.CypherPattern>}

def rejects_dangling_label_colon():
  {==}

law rejects_dangling_second_label_colon:
  {parse_pattern_expr_text("(a:A:)") == P.parse_error{"expected identifier", 5} : P.CypherParse<A.CypherPattern>}

def rejects_dangling_second_label_colon():
  {==}

law rejects_map_without_colon:
  {parse_pattern_expr_text("(a {name 1})") == P.parse_error{"expected ':' after map key", 9} : P.CypherParse<A.CypherPattern>}

def rejects_map_without_colon():
  {==}

law rejects_map_without_value:
  {parse_pattern_expr_text("(a {name:})") == P.parse_error{"expected expression", 9} : P.CypherParse<A.CypherPattern>}

def rejects_map_without_value():
  {==}

law rejects_unclosed_map:
  {parse_pattern_expr_text("(a {name: 1)") == P.parse_error{"expected ',' or '}'", 11} : P.CypherParse<A.CypherPattern>}

def rejects_unclosed_map():
  {==}

law rejects_trailing_map_comma:
  {parse_pattern_expr_text("(a {name: 1,})") == P.parse_error{"expected identifier", 12} : P.CypherParse<A.CypherPattern>}

def rejects_trailing_map_comma():
  {==}

law rejects_missing_where_predicate:
  {parse_pattern_expr_text("(a WHERE)") == P.parse_error{"expected expression", 8} : P.CypherParse<A.CypherPattern>}

def rejects_missing_where_predicate():
  {==}

law rejects_unclosed_relationship:
  {parse_pattern_expr_text("(a)-[:R->(b)") == P.parse_error{"expected symbol", 7} : P.CypherParse<A.CypherPattern>}

def rejects_unclosed_relationship():
  {==}

law rejects_relationship_without_dash:
  {parse_pattern_expr_text("(a)[:R]->(b)") == P.parse_error{"unexpected token after pattern expression", 3} : P.CypherParse<A.CypherPattern>}

def rejects_relationship_without_dash():
  {==}

law rejects_single_dash_relationship:
  {parse_pattern_expr_text("(a)-(b)") == P.parse_error{"expected symbol", 4} : P.CypherParse<A.CypherPattern>}

def rejects_single_dash_relationship():
  {==}

law rejects_range_without_star:
  {parse_pattern_expr_text("(a)-[:R 2]->(b)") == P.parse_error{"expected symbol", 8} : P.CypherParse<A.CypherPattern>}

def rejects_range_without_star():
  {==}

law rejects_non_numeric_range:
  {parse_pattern_expr_text("(a)-[:R*x]->(b)") == P.parse_error{"expected symbol", 8} : P.CypherParse<A.CypherPattern>}

def rejects_non_numeric_range():
  {==}

law rejects_non_numeric_range_maximum:
  {parse_pattern_expr_text("(a)-[:R*1..x]->(b)") == P.parse_error{"expected symbol", 11} : P.CypherParse<A.CypherPattern>}

def rejects_non_numeric_range_maximum():
  {==}

law rejects_dangling_pattern_comma:
  {parse_pattern_expr_text("(a),") == P.parse_error{"expected symbol", 4} : P.CypherParse<A.CypherPattern>}

def rejects_dangling_pattern_comma():
  {==}

law rejects_named_pattern_without_chain:
  {parse_pattern_expr_text("p =") == P.parse_error{"expected symbol", 3} : P.CypherParse<A.CypherPattern>}

def rejects_named_pattern_without_chain():
  {==}

law rejects_trailing_pattern_token:
  {parse_pattern_expr_text("(a) b") == P.parse_error{"unexpected token after pattern expression", 4} : P.CypherParse<A.CypherPattern>}

def rejects_trailing_pattern_token():
  {==}

law parses_parenthesized_exists:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS ((a)-[:R]->(b))")) == Some{
    A.expr_exists{
      one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"})
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_parenthesized_exists():
  {==}

law rejects_exists_without_keyword:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("MATCH (a)")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_exists_without_keyword():
  {==}

law rejects_exists_without_body:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_exists_without_body():
  {==}

law rejects_exists_without_pattern_wrapper:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS (a)")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_exists_without_pattern_wrapper():
  {==}

law rejects_unclosed_exists_wrapper:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS ((a)")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_unclosed_exists_wrapper():
  {==}

law rejects_invalid_exists_body:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS [(a)]")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_invalid_exists_body():
  {==}

law rejects_trailing_exists_token:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("EXISTS ((a)) b")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_trailing_exists_token():
  {==}

law parses_pattern_comprehension_without_where:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(a)-[:R]->(b) | a]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"}),
      None{},
      A.expr_variable{"a"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_without_where():
  {==}

law parses_pattern_comprehension_with_where:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(a)-[:R]->(b) WHERE a.age > 30 | a.name]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      one_segment_pattern(Some{"a"}, plain_relationship(A.direction_right{}, ["R"]), Some{"b"}),
      Some{
        A.expr_binary{
          A.binary_gt{},
          A.expr_property{A.expr_variable{"a"}, "age"},
          A.expr_literal{A.cypher_integer{30}},
        }
      },
      A.expr_property{A.expr_variable{"a"}, "name"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_with_where():
  {==}

law parses_pattern_comprehension_binary_projection:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(a) | a.age + 1]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      A.cypher_pattern{[A.pattern_part_anonymous{plain_chain(plain_node(Some{"a"}), Nil{})}]},
      None{},
      A.expr_binary{
        A.binary_add{},
        A.expr_property{A.expr_variable{"a"}, "age"},
        A.expr_literal{A.cypher_integer{1}},
      },
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_binary_projection():
  {==}

law parses_pattern_comprehension_named_part:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[p = (a)-->(b) WHERE a = b | a]"
  )) == Some{
    A.expr_pattern_comprehension{
      "a",
      A.cypher_pattern{
        [
          A.pattern_part_named{
            "p",
            plain_chain(
              plain_node(Some{"a"}),
              [plain_segment(plain_relationship(A.direction_right{}, Nil{}), plain_node(Some{"b"}))]
            ),
          }
        ]
      },
      Some{
        A.expr_binary{
          A.binary_eq{},
          A.expr_variable{"a"},
          A.expr_variable{"b"},
        }
      },
      A.expr_variable{"a"},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_pattern_comprehension_named_part():
  {==}

law parses_anonymous_pattern_comprehension:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(:R) | 1]"
  )) == Some{
    A.expr_pattern_comprehension{
      "",
      A.cypher_pattern{
        [
          A.pattern_part_anonymous{
            plain_chain(A.cypher_node_pattern{None{}, ["R"], None{}, None{}}, Nil{})
          }
        ]
      },
      None{},
      A.expr_literal{A.cypher_integer{1}},
    }
  } : Maybe<&2, A.CypherExpr>}

def parses_anonymous_pattern_comprehension():
  {==}

law rejects_pattern_comprehension_without_bracket:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text("(a) | a")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_pattern_comprehension_without_bracket():
  {==}

law rejects_pattern_comprehension_without_pipe:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text("[(a) a]")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_pattern_comprehension_without_pipe():
  {==}

law rejects_pattern_comprehension_without_projection:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text("[(a) |]")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_pattern_comprehension_without_projection():
  {==}

law rejects_pattern_comprehension_without_where_expr:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text("[(a) WHERE | a]")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_pattern_comprehension_without_where_expr():
  {==}

law rejects_unclosed_pattern_comprehension:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text("[(a) | a")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_unclosed_pattern_comprehension():
  {==}

law rejects_pattern_comprehension_trailing_token:
  {parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text("[(a) | a] b")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_pattern_comprehension_trailing_token():
  {==}

# node properties are full expressions, inside expressions too
law parses_comprehension_with_call_in_properties:
  {Maybe.is_some(&2, A.CypherExpr, parsed_value(A.CypherExpr, parse_pattern_comprehension_expr_text(
    "[(a)-->(m {k: size([1, 2])}) | m.k]"
  ))) == True{} : Bool}

def parses_comprehension_with_call_in_properties():
  {==}

# a map has no trailing comma
law rejects_trailing_map_comma_in_expression:
  {parsed_value(A.CypherExpr, parse_exists_expr_text("{a: 1,}")) == None{} : Maybe<&2, A.CypherExpr>}

def rejects_trailing_map_comma_in_expression():
  {==}
