import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./PatternParser.bend as PP
import ./ExtendedParser.bend as EP
import ./UpdateParser.bend as UP

# The laws of UpdateParser.bend.

def update_clauses_result(
  result: P.CypherParse<UP.CypherUpdateParseValue>
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  match result:
    case P.parse_ok{UP.update_clauses_value{clauses}, state}:
      P.parse_ok{clauses, state}
    case P.parse_error{message, offset}:
      P.parse_error{message, offset}
    case _:
      P.parse_error{"internal updating clauses parser error", 0}

def parse_succeeds(A: Data, r: P.CypherParse<A>) -> Bool:
  match r:
    case P.parse_ok{_, _}:
      True{}
    case P.parse_error{_, _}:
      False{}

def parse_updating_clauses(
  +state: P.CypherParseState,
  +fuel: Nat
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  update_clauses_result(UP.parse_update_go(fuel, state, UP.update_list_mode{Nil{}}, P.peek_token(state)))

def parse_updating_clauses_text(
  +text: String
) -> P.CypherParse<List<&2, A.CypherUpdatingClause>>:
  P.parse_whole(~List<&2, A.CypherUpdatingClause>, ~(+state => parse_updating_clauses(state, 1073741824n)), "updating clauses", text)

law parses_create:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "CREATE (a:Person)-[:KNOWS]->(b:Person)"
  )) == Some{
    A.clause_create{
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  None{},
                  ["KNOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, ["Person"], None{}, None{}},
              },
            ],
          },
        }],
      },
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_create():
  {==}

law parses_merge_actions:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "MERGE (a:Person) ON CREATE SET a.created = true ON MATCH SET a.seen = false"
  )) == Some{
    A.clause_merge{
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
            Nil{},
          },
        }],
      },
      [
        A.merge_on_match{
          [
            A.set_property{
              A.expr_property{A.expr_variable{"a"}, "seen"},
              A.expr_literal{A.cypher_bool{False{}}},
            },
          ],
        },
        A.merge_on_create{
          [
            A.set_property{
              A.expr_property{A.expr_variable{"a"}, "created"},
              A.expr_literal{A.cypher_bool{True{}}},
            },
          ],
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_merge_actions():
  {==}

law parses_merge_without_actions:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "MERGE (n:Person)"
  )) == Some{
    A.clause_merge{
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"n"}, ["Person"], None{}, None{}},
            Nil{},
          },
        }],
      },
      Nil{},
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_merge_without_actions():
  {==}

law parses_set_items:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "SET n.name = 'Ada', n = n, n:Person:Employee"
  )) == Some{
    A.clause_set{
      [
        A.set_property{
          A.expr_property{A.expr_variable{"n"}, "name"},
          A.expr_literal{A.cypher_string{"Ada"}},
        },
        A.set_variable{"n", A.expr_variable{"n"}},
        A.set_labels{"n", ["Person", "Employee"]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_set_items():
  {==}

law parses_parenthesized_set_target:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "SET (n).name = 'neo4j'"
  )) == Some{
    A.clause_set{
      [
        A.set_property{
          A.expr_property{A.expr_variable{"n"}, "name"},
          A.expr_literal{A.cypher_string{"neo4j"}},
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_parenthesized_set_target():
  {==}

law rejects_label_as_delete_target:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text("DELETE n:T")) == None{} : Maybe<&2, A.CypherUpdatingClause>}

def rejects_label_as_delete_target():
  {==}

law parses_set_equality_value:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "SET n = a = b"
  )) == Some{
    A.clause_set{
      [
        A.set_variable{
          "n",
          A.expr_binary{A.binary_eq{}, A.expr_variable{"a"}, A.expr_variable{"b"}},
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_set_equality_value():
  {==}

law parses_label_assignment:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "SET n:Person = ['Employee', 'Admin']"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_set{},
          A.expr_list{
            [
              A.expr_literal{A.cypher_string{"Employee"}},
              A.expr_literal{A.cypher_string{"Admin"}},
            ]
          },
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_label_assignment():
  {==}

law parses_label_addition:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "SET n:Person += ['Employee']"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_add{},
          A.expr_list{[A.expr_literal{A.cypher_string{"Employee"}}]},
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_label_addition():
  {==}

law parses_label_removal:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "SET n:Person -= ['Employee']"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_remove{},
          A.expr_list{[A.expr_literal{A.cypher_string{"Employee"}}]},
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_label_removal():
  {==}

law parses_remove_items:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "REMOVE n.name, n:Person:Employee"
  )) == Some{
    A.clause_remove{
      [
        A.remove_property{A.expr_property{A.expr_variable{"n"}, "name"}},
        A.remove_labels{"n", ["Person", "Employee"]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_remove_items():
  {==}

law parses_delete:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "DELETE a, b, keep([1, 2])"
  )) == Some{
    A.clause_delete{
      False{},
      [
        A.expr_variable{"a"},
        A.expr_variable{"b"},
        A.expr_function{
          "keep",
          [A.expr_list{
            [
              A.expr_literal{A.int(1)},
              A.expr_literal{A.int(2)},
            ],
          }],
          False{},
        },
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_delete():
  {==}

law parses_detach_delete:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "DETACH DELETE a, b"
  )) == Some{
    A.clause_delete{
      True{},
      [A.expr_variable{"a"}, A.expr_variable{"b"}],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_detach_delete():
  {==}

law parses_foreach_updates:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "FOREACH (x IN [1, 2] | CREATE (n:Item) SET n.value = x REMOVE n.old DELETE n)"
  )) == Some{
    A.clause_foreach{
      "x",
      A.expr_list{
        [
          A.expr_literal{A.int(1)},
          A.expr_literal{A.int(2)},
        ],
      },
      [
        A.clause_create{
          A.cypher_pattern{
            [A.pattern_part_anonymous{
              A.cypher_pattern_chain{
                A.cypher_node_pattern{
                  Some{"n"},
                  ["Item"],
                  None{},
                  None{},
                },
                Nil{},
              },
            }],
          },
        },
        A.clause_set{
          [
            A.set_property{
              A.expr_property{A.expr_variable{"n"}, "value"},
              A.expr_variable{"x"},
            },
          ],
        },
        A.clause_remove{
          [A.remove_property{A.expr_property{A.expr_variable{"n"}, "old"}}],
        },
        A.clause_delete{False{}, [A.expr_variable{"n"}]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_foreach_updates():
  {==}

law parses_nested_foreach:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "FOREACH (x IN [1] | FOREACH (y IN [x] | SET y.ready = true) DETACH DELETE x)"
  )) == Some{
    A.clause_foreach{
      "x",
      A.expr_list{[A.expr_literal{A.int(1)}]},
      [
        A.clause_foreach{
          "y",
          A.expr_list{[A.expr_variable{"x"}]},
          [
            A.clause_set{
              [
                A.set_property{
                  A.expr_property{A.expr_variable{"y"}, "ready"},
                  A.expr_literal{A.cypher_bool{True{}}},
                },
              ],
            },
          ],
        },
        A.clause_delete{True{}, [A.expr_variable{"x"}]},
      ],
    },
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_nested_foreach():
  {==}

law parses_updating_clause_sequence:
  {P.parsed_value(List<&2, A.CypherUpdatingClause>, parse_updating_clauses_text(
    "CREATE (n) SET n.ready = true DELETE n"
  )) == Some{
    [
      A.clause_create{
        A.cypher_pattern{
          [A.pattern_part_anonymous{
            A.cypher_pattern_chain{
              A.cypher_node_pattern{Some{"n"}, Nil{}, None{}, None{}},
              Nil{},
            },
          }],
        },
      },
      A.clause_set{
        [
          A.set_property{
            A.expr_property{A.expr_variable{"n"}, "ready"},
            A.expr_literal{A.cypher_bool{True{}}},
          },
        ],
      },
      A.clause_delete{False{}, [A.expr_variable{"n"}]},
    ],
  } : Maybe<&2, List<&2, A.CypherUpdatingClause>>}

def parses_updating_clause_sequence():
  {==}

law rejects_create_without_pattern:
  {UP.parse_update_clause_text("CREATE") == P.parse_error{"expected symbol", 6} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_create_without_pattern():
  {==}

law rejects_merge_without_action_kind:
  {UP.parse_update_clause_text("MERGE (n) ON SET n.x = 1") == P.parse_error{
    "expected CREATE or MATCH after ON",
    13,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_merge_without_action_kind():
  {==}

law rejects_merge_action_without_set:
  {UP.parse_update_clause_text("MERGE (n) ON CREATE REMOVE n.x") == P.parse_error{
    "expected keyword",
    20,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_merge_action_without_set():
  {==}

law rejects_set_without_value:
  {UP.parse_update_clause_text("SET n =") == P.parse_error{"expected expression", 7} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_set_without_value():
  {==}

law rejects_set_without_target:
  {UP.parse_update_clause_text("SET") == P.parse_error{"expected identifier", 3} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_set_without_target():
  {==}

law rejects_label_update_on_expression:
  {UP.parse_update_clause_text("SET n.x:Person") == P.parse_error{
    "label updates require a variable",
    7,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_label_update_on_expression():
  {==}

law rejects_split_label_operator:
  {UP.parse_update_clause_text("SET n:Person + = ['Employee']") == P.parse_error{
    "unexpected token after updating clause",
    13,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_split_label_operator():
  {==}

law parses_dynamic_label_update:
  {P.parsed_value(A.CypherUpdatingClause, UP.parse_update_clause_text(
    "SET n:Person += $labels"
  )) == Some{
    A.clause_set{
      [
        A.set_label_update{
          "n",
          A.label_operation_add{},
          A.expr_parameter{"labels"},
        }
      ]
    }
  } : Maybe<&2, A.CypherUpdatingClause>}

def parses_dynamic_label_update():
  {==}

law rejects_trailing_set_comma:
  {UP.parse_update_clause_text("SET n = 1,") == P.parse_error{"expected identifier", 10} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_trailing_set_comma():
  {==}

law rejects_remove_variable_without_label:
  {UP.parse_update_clause_text("REMOVE n") == P.parse_error{
    "expected ':' after REMOVE variable",
    8,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_remove_variable_without_label():
  {==}

law rejects_delete_without_expression:
  {UP.parse_update_clause_text("DELETE") == P.parse_error{"expected expression", 6} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_delete_without_expression():
  {==}

law rejects_detach_without_delete:
  {UP.parse_update_clause_text("DETACH n") == P.parse_error{"expected keyword", 7} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_detach_without_delete():
  {==}

law rejects_foreach_without_in:
  {UP.parse_update_clause_text("FOREACH (x xs)") == P.parse_error{"expected keyword", 11} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_foreach_without_in():
  {==}

law rejects_foreach_without_pipe:
  {UP.parse_update_clause_text("FOREACH (x IN [])") == P.parse_error{"expected symbol", 16} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_foreach_without_pipe():
  {==}

law rejects_empty_foreach_body:
  {UP.parse_update_clause_text("FOREACH (x IN [] | )") == P.parse_error{
    "expected updating clause in FOREACH",
    19,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_empty_foreach_body():
  {==}

# a FOREACH body is a sequence of updating clauses (as in Neo4j), not '|'-separated
law accepts_foreach_update_sequence:
  {parse_succeeds(A.CypherUpdatingClause, UP.parse_update_clause_text("FOREACH (x IN [] | CREATE (n) SET n.x = 1)")) == True{} : Bool}

def accepts_foreach_update_sequence():
  {==}

law rejects_pipe_between_foreach_updates:
  {UP.parse_update_clause_text("FOREACH (x IN [] | CREATE (n) | SET n.x = 1)") == P.parse_error{
    "expected an updating clause or ')' in FOREACH",
    30,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_pipe_between_foreach_updates():
  {==}

law rejects_unknown_updating_clause:
  {UP.parse_update_clause_text("MATCH (n)") == P.parse_error{"expected updating clause", 0} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_unknown_updating_clause():
  {==}

law rejects_trailing_query_token:
  {UP.parse_update_clause_text("CREATE (n) RETURN n") == P.parse_error{
    "unexpected token after updating clause",
    11,
  } : P.CypherParse<A.CypherUpdatingClause>}

def rejects_trailing_query_token():
  {==}

law rejects_exhausted_update_fuel:
  {UP.parse_update_clause(
    P.cypher_parse_state{
      [T.cypher_token{T.token_keyword{T.keyword_create{}}, "CREATE", 0}],
      0,
      6,
    },
    0n
  ) == P.parse_error{"update fuel exhausted", 0} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_exhausted_update_fuel():
  {==}

law rejects_lexical_error:
  {UP.parse_update_clause_text("CREATE 'unterminated") == P.parse_error{"unterminated string", 7} : P.CypherParse<A.CypherUpdatingClause>}

def rejects_lexical_error():
  {==}
