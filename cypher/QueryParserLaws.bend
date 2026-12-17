import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./ExtendedParser.bend as E
import ./ProcedureParser.bend as PR
import ./UpdateParser.bend as UP
import ./QueryParser.bend as QP

# The laws of QueryParser.bend.

def parse_match_text(+text: String) -> P.CypherParse<A.CypherReadingClause>:
  P.parse_whole(~A.CypherReadingClause, ~(state => QP.parse_match_clause(state)), "MATCH", text)

law parses_match_return:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "MATCH (a:Person)-[:KNOWS]->(b:Person) RETURN a, b"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_match{
            False{},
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
            None{},
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [
            A.cypher_return_item{A.expr_variable{"a"}, None{}, "a"},
            A.cypher_return_item{A.expr_variable{"b"}, None{}, "b"},
          ],
          None{},
          Nil{},
          None{},
          None{},
        },
      },
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_match_return():
  {==}

law parses_star_projection:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "RETURN *"
  )) == Some{
    A.query_single{
      Nil{},
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_star{}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        },
      },
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_star_projection():
  {==}

law parses_unwind_with_return:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "UNWIND [1, 2] AS n WITH n WHERE n > 1 RETURN n AS value"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{
              [
                A.expr_literal{A.int(1)},
                A.expr_literal{A.int(2)},
              ]
            },
            "n",
          }
        },
        A.clause_reading{
          A.clause_with{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"n"}, None{}, "n"}],
              Some{
                A.expr_binary{
                  A.binary_gt{},
                  A.expr_variable{"n"},
                  A.expr_literal{A.int(1)},
                }
              },
              Nil{},
              None{},
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"n"}, Some{"value"}, "n"}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_unwind_with_return():
  {==}

law parses_union_all:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "MATCH (a) RETURN a UNION ALL MATCH (b) RETURN b"
  )) == Some{
    A.query_union{
      [
        A.query_single{
          [
            A.clause_reading{
              A.clause_match{
                False{},
                A.cypher_pattern{
                  [A.pattern_part_anonymous{
                    A.cypher_pattern_chain{
                      A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
                      Nil{},
                    },
                  }],
                },
                None{},
              }
            },
          ],
          Some{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"a"}, None{}, "a"}],
              None{},
              Nil{},
              None{},
              None{},
            },
          },
        },
        A.query_single{
          [
            A.clause_reading{
              A.clause_match{
                False{},
                A.cypher_pattern{
                  [A.pattern_part_anonymous{
                    A.cypher_pattern_chain{
                      A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
                      Nil{},
                    },
                  }],
                },
                None{},
              }
            },
          ],
          Some{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"b"}, None{}, "b"}],
              None{},
              Nil{},
              None{},
              None{},
            },
          },
        },
      ],
      True{},
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_union_all():
  {==}

law parses_call_query:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "CALL db.labels() YIELD label AS name RETURN name"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_call{
            A.cypher_procedure_call{
              Some{"db"},
              "labels",
              Nil{},
              [A.cypher_yield_item{"label", Some{"name"}}],
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"name"}, None{}, "name"}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_call_query():
  {==}

law parses_match_set_return:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "MATCH (a:Person) SET a.age = 31 RETURN a.age"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_match{
            False{},
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
                  Nil{},
                }
              }]
            },
            None{},
          }
        },
        A.clause_updating{
          A.clause_set{
            [
              A.set_property{
                A.expr_property{A.expr_variable{"a"}, "age"},
                A.expr_literal{A.int(31)},
              }
            ]
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_property{A.expr_variable{"a"}, "age"}, None{}, "a.age"}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_match_set_return():
  {==}

law parses_updating_only_query:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "CREATE (a:Person {name: 'Ada'})"
  )) == Some{
    A.query_single{
      [
        A.clause_updating{
          A.clause_create{
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{
                    Some{"a"},
                    ["Person"],
                    Some{
                      A.expr_map{
                        [A.cypher_map_entry_expr{
                          "name",
                          A.expr_literal{A.cypher_string{"Ada"}},
                        }]
                      }
                    },
                    None{},
                  },
                  Nil{},
                }
              }]
            }
          }
        },
      ],
      None{},
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_updating_only_query():
  {==}

law rejects_empty_return:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text("RETURN")) == None{} : Maybe<&2, A.CypherQuery>}

def rejects_empty_return():
  {==}

law parses_call_without_return:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text("CALL foo()")) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_call{
            A.cypher_procedure_call{None{}, "foo", Nil{}, Nil{}, None{}}
          }
        },
      ],
      None{},
    }
  } : Maybe<&2, A.CypherQuery>}

def parses_call_without_return():
  {==}

law parses_interleaved_update_with:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "UNWIND [1] AS x CREATE () WITH x RETURN x"
  )) == Some{
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{[A.expr_literal{A.int(1)}]},
            "x",
          }
        },
        A.clause_updating{
          A.clause_create{
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{None{}, Nil{}, None{}, None{}},
                  Nil{},
                }
              }]
            }
          }
        },
        A.clause_reading{
          A.clause_with{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"x"}, None{}, "x"}],
              None{},
              Nil{},
              None{},
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"x"}, None{}, "x"}],
          None{},
          Nil{},
          None{},
          None{},
        },
      },
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_interleaved_update_with():
  {==}

law rejects_reading_after_update_without_with:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text("CREATE (a) MATCH (b) RETURN a")) == None{} : Maybe<&2, A.CypherQuery>}

def rejects_reading_after_update_without_with():
  {==}

law parses_non_reserved_keyword_label:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text("CREATE (:Begin)")) == Some{
    A.query_single{
      [
        A.clause_updating{
          A.clause_create{
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{None{}, ["Begin"], None{}, None{}},
                  Nil{},
                }
              }]
            }
          }
        },
      ],
      None{},
    },
  } : Maybe<&2, A.CypherQuery>}

def parses_non_reserved_keyword_label():
  {==}

# A label is a schema name, which may be a reserved word (openCypher 9's
# SchemaName; the TCK uses [:CONTAINS], [:IN] and {null: ...}).
law accepts_reserved_keyword_label:
  {Maybe.is_some(&2, A.CypherQuery, P.parsed_value(A.CypherQuery, QP.parse_query_text("CREATE (:Match)"))) == True{} : Bool}

def accepts_reserved_keyword_label():
  {==}

law rejects_mixed_union_modes:
  {P.parsed_value(A.CypherQuery, QP.parse_query_text(
    "RETURN 1 UNION RETURN 2 UNION ALL RETURN 3"
  )) == None{} : Maybe<&2, A.CypherQuery>}

def rejects_mixed_union_modes():
  {==}

# --- MATCH laws ----------------------------------------------------------------

law parses_relationship_pattern:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a:Person)-[:KNOWS]->(b:Person)"
  )) == Some{
    A.clause_match{
      False{},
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
      None{},
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_relationship_pattern():
  {==}

law parses_pipe_separated_relationship_kinds:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)-[r:KNOWS|HATES|FOLLOWS]->(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  Some{"r"},
                  ["KNOWS", "HATES", "FOLLOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_pipe_separated_relationship_kinds():
  {==}

law parses_optional_match_with_where:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "OPTIONAL MATCH (a)-[r:KNOWS*2]->(b) WHERE a.name = 'alpha'"
  )) == Some{
    A.clause_match{
      True{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  Some{"r"},
                  ["KNOWS"],
                  A.range_exact{2},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      Some{
        A.expr_binary{
          A.binary_eq{},
          A.expr_property{A.expr_variable{"a"}, "name"},
          A.expr_literal{A.cypher_string{"alpha"}},
        },
      },
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_optional_match_with_where():
  {==}

law parses_left_relationship:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)<-[:KNOWS]-(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_left{},
                  None{},
                  ["KNOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    },
  } : Maybe<&2, A.CypherReadingClause>}

def parses_left_relationship():
  {==}

law parses_node_properties_and_predicate:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a:Person {name: 'Ada'} WHERE a.age > 30)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{
              Some{"a"},
              ["Person"],
              Some{
                A.expr_map{
                  [A.cypher_map_entry_expr{
                    "name",
                    A.expr_literal{A.cypher_string{"Ada"}},
                  }]
                }
              },
              Some{
                A.expr_binary{
                  A.binary_gt{},
                  A.expr_property{A.expr_variable{"a"}, "age"},
                  A.expr_literal{A.int(30)},
                }
              },
            },
            Nil{},
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_node_properties_and_predicate():
  {==}

law parses_bounded_relationship_properties:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)-[r:KNOWS*1..3 {since: 2020} WHERE r.active]-(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_none{},
                  Some{"r"},
                  ["KNOWS"],
                  A.range_bounds{Some{1}, Some{3}},
                  Some{
                    A.expr_map{
                      [A.cypher_map_entry_expr{
                        "since",
                        A.expr_literal{A.int(2020)},
                      }]
                    }
                  },
                  Some{A.expr_property{A.expr_variable{"r"}, "active"}},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_bounded_relationship_properties():
  {==}

law parses_named_pattern:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH p = (a)-->(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_named{
          "p",
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_right{},
                  None{},
                  Nil{},
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_named_pattern():
  {==}

law parses_bidirectional_relationship:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)<-[:KNOWS]->(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_both{},
                  None{},
                  ["KNOWS"],
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_bidirectional_relationship():
  {==}

law parses_undirected_bare_relationship:
  {P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)--(b)"
  )) == Some{
    A.clause_match{
      False{},
      A.cypher_pattern{
        [A.pattern_part_anonymous{
          A.cypher_pattern_chain{
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
            [
              A.cypher_relationship_segment{
                A.cypher_relationship_pattern{
                  A.direction_none{},
                  None{},
                  Nil{},
                  A.range_none{},
                  None{},
                  None{},
                },
                A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
              },
            ],
          },
        }],
      },
      None{},
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_undirected_bare_relationship():
  {==}

# a range whose maximum is below its minimum is legal; it matches nothing
law accepts_reversed_relationship_range:
  {Maybe.is_some(&2, A.CypherReadingClause, P.parsed_value(A.CypherReadingClause, parse_match_text(
    "MATCH (a)-[*3..1]->(b)"
  ))) == True{} : Bool}

def accepts_reversed_relationship_range():
  {==}
