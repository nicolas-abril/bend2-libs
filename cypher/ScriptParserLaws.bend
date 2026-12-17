import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Lexer.bend as L
import ./Parser.bend as P
import ./QueryParser.bend as Q
import ./ScriptParser.bend as SP

# The laws of ScriptParser.bend.

# --- Laws --------------------------------------------------------------------

law parses_transaction_script:
  {SP.parsed_script_value(SP.parse_script_text(
    "BEGIN TRANSACTION; MATCH (a) RETURN a; COMMIT TRANSACTION;"
  )) == Some{
    A.cypher_script{
      [
        A.statement_begin{},
        A.statement_query{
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
                      }
                    }]
                  },
                  None{},
                }
              }
            ],
            Some{
              A.cypher_projection{
                False{},
                [A.cypher_return_item{A.expr_variable{"a"}, None{}, "a"}],
                None{},
                Nil{},
                None{},
                None{},
              }
            },
          }
        },
        A.statement_commit{},
      ]
    }
  } : Maybe<&2, A.CypherScript>}

def parses_transaction_script():
  {==}

law parses_rollback_script:
  {SP.parsed_script_value(SP.parse_script_text(
    "BEGIN; RETURN 1; ROLLBACK;"
  )) == Some{
    A.cypher_script{
      [
        A.statement_begin{},
        A.statement_query{
          A.query_single{
            Nil{},
            Some{
              A.cypher_projection{
                False{},
                [A.cypher_return_item{A.expr_literal{A.int(1)}, None{}, "1"}],
                None{},
                Nil{},
                None{},
                None{},
              }
            },
          }
        },
        A.statement_rollback{},
      ]
    }
  } : Maybe<&2, A.CypherScript>}

def parses_rollback_script():
  {==}

law empty_script_is_valid:
  {SP.parsed_script_value(SP.parse_script_text(";;")) == Some{A.cypher_script{Nil{}}} : Maybe<&2, A.CypherScript>}

def empty_script_is_valid():
  {==}

law rejects_invalid_script_statement:
  {SP.parsed_script_value(SP.parse_script_text("MATCH")) == None{} : Maybe<&2, A.CypherScript>}

def rejects_invalid_script_statement():
  {==}
