import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./ExtendedParser.bend as E
import ./ProcedureParser.bend as PR

# The laws of ProcedureParser.bend.

def parse_call_text(+text: String) -> P.CypherParse<A.CypherReadingClause>:
  P.parse_whole(~A.CypherReadingClause, ~(state => PR.parse_call_clause(state)), "CALL", text)

law parses_unqualified_call_without_arguments:
  {parse_call_text("CALL ping()") == P.parse_ok{
    A.clause_call{
      A.cypher_procedure_call{None{}, "ping", Nil{}, Nil{}, None{}},
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 11}],
      4,
      11,
    },
  } : P.CypherParse<A.CypherReadingClause>}

def parses_unqualified_call_without_arguments():
  {==}

law parses_qualified_call_with_arguments:
  {parse_call_text(
    "CALL db.search(1, name + 2, f(x))"
  ) == P.parse_ok{
    A.clause_call{
      A.cypher_procedure_call{
        Some{"db"},
        "search",
        [
          A.expr_literal{A.int(1)},
          A.expr_binary{
            A.binary_add{},
            A.expr_variable{"name"},
            A.expr_literal{A.int(2)},
          },
          A.expr_function{"f", [A.expr_variable{"x"}], False{}},
        ],
        Nil{},
        None{},
      },
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 33}],
      16,
      33,
    },
  } : P.CypherParse<A.CypherReadingClause>}

def parses_qualified_call_with_arguments():
  {==}

law parses_yield_aliases:
  {parse_call_text(
    "CALL db.search(name) YIELD name AS person, count AS total"
  ) == P.parse_ok{
    A.clause_call{
      A.cypher_procedure_call{
        Some{"db"},
        "search",
        [A.expr_variable{"name"}],
        [
          A.cypher_yield_item{"name", Some{"person"}},
          A.cypher_yield_item{"count", Some{"total"}},
        ],
        None{},
      },
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 57}],
      15,
      57,
    },
  } : P.CypherParse<A.CypherReadingClause>}

def parses_yield_aliases():
  {==}

law parses_yield_without_alias:
  {parse_call_text("CALL ping() YIELD value") == P.parse_ok{
    A.clause_call{
      A.cypher_procedure_call{
        None{},
        "ping",
        Nil{},
        [A.cypher_yield_item{"value", None{}}],
        None{},
      },
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 23}],
      6,
      23,
    },
  } : P.CypherParse<A.CypherReadingClause>}

def parses_yield_without_alias():
  {==}

law parses_yield_where:
  {parse_call_text(
    "CALL db.search(name) YIELD name AS person WHERE person.age >= 18"
  ) == P.parse_ok{
    A.clause_call{
      A.cypher_procedure_call{
        Some{"db"},
        "search",
        [A.expr_variable{"name"}],
        [A.cypher_yield_item{"name", Some{"person"}}],
        Some{
          A.expr_binary{
            A.binary_ge{},
            A.expr_property{A.expr_variable{"person"}, "age"},
            A.expr_literal{A.int(18)},
          },
        },
      },
    },
    P.cypher_parse_state{
      [T.cypher_token{T.token_eof{}, "", 64}],
      17,
      64,
    },
  } : P.CypherParse<A.CypherReadingClause>}

def parses_yield_where():
  {==}

law parses_call_clause_wrapper:
  {PR.parse_call_clause(P.cypher_parse_state{
    [
      T.cypher_token{T.token_keyword{T.keyword_call{}}, "CALL", 0},
      T.cypher_token{T.token_identifier{"other"}, "other", 5},
      T.cypher_token{T.token_symbol{T.symbol_lparen{}}, "(", 10},
      T.cypher_token{T.token_symbol{T.symbol_rparen{}}, ")", 11},
      T.cypher_token{T.token_keyword{T.keyword_return{}}, "RETURN", 12},
      T.cypher_token{T.token_identifier{"x"}, "x", 19},
      T.cypher_token{T.token_eof{}, "", 20},
    ],
    0,
    20,
  }) == P.parse_ok{
    A.clause_call{
      A.cypher_procedure_call{None{}, "other", Nil{}, Nil{}, None{}},
    },
    P.cypher_parse_state{
      [
        T.cypher_token{T.token_keyword{T.keyword_return{}}, "RETURN", 12},
        T.cypher_token{T.token_identifier{"x"}, "x", 19},
        T.cypher_token{T.token_eof{}, "", 20},
      ],
      4,
      20,
    },
  } : P.CypherParse<A.CypherReadingClause>}

def parses_call_clause_wrapper():
  {==}

law parses_multi_segment_namespace:
  {P.parsed_value(A.CypherReadingClause, parse_call_text(
    "CALL test.my.proc(1) YIELD out"
  )) == Some{
    A.clause_call{
      A.cypher_procedure_call{
        Some{"test.my"},
        "proc",
        [A.expr_literal{A.int(1)}],
        [A.cypher_yield_item{"out", None{}}],
        None{},
      }
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_multi_segment_namespace():
  {==}

law rejects_call_without_name:
  {parse_call_text("CALL") == P.parse_error{"expected identifier", 4} : P.CypherParse<A.CypherReadingClause>}

def rejects_call_without_name():
  {==}

law parses_call_without_parentheses:
  {P.parsed_value(A.CypherReadingClause, parse_call_text("CALL test.ping YIELD *")) == Some{
    A.clause_call{
      A.cypher_procedure_call{
        Some{"test"},
        "ping",
        [A.expr_star{}],
        [A.cypher_yield_item{"*", None{}}],
        None{},
      }
    }
  } : Maybe<&2, A.CypherReadingClause>}

def parses_call_without_parentheses():
  {==}

law rejects_malformed_qualified_name:
  {parse_call_text("CALL db.()") == P.parse_error{"expected identifier", 8} : P.CypherParse<A.CypherReadingClause>}

def rejects_malformed_qualified_name():
  {==}

law rejects_trailing_argument_comma:
  {parse_call_text("CALL ping(1,)") == P.parse_error{"expected expression", 12} : P.CypherParse<A.CypherReadingClause>}

def rejects_trailing_argument_comma():
  {==}

law rejects_unclosed_arguments:
  {parse_call_text("CALL ping(1") == P.parse_error{"expected ',' or ')'", 11} : P.CypherParse<A.CypherReadingClause>}

def rejects_unclosed_arguments():
  {==}

law rejects_yield_without_item:
  {parse_call_text("CALL ping() YIELD") == P.parse_error{"expected identifier", 17} : P.CypherParse<A.CypherReadingClause>}

def rejects_yield_without_item():
  {==}

law rejects_yield_alias_without_name:
  {parse_call_text("CALL ping() YIELD x AS") == P.parse_error{"expected identifier", 22} : P.CypherParse<A.CypherReadingClause>}

def rejects_yield_alias_without_name():
  {==}

law rejects_where_without_expression:
  {parse_call_text("CALL ping() WHERE") == P.parse_error{"expected expression", 17} : P.CypherParse<A.CypherReadingClause>}

def rejects_where_without_expression():
  {==}

law rejects_tokens_after_call:
  {parse_call_text("CALL ping() RETURN x") == P.parse_error{"unexpected token after CALL", 12} : P.CypherParse<A.CypherReadingClause>}

def rejects_tokens_after_call():
  {==}
