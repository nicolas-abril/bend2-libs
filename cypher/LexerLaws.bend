import Base
import ./Tokens.bend as T
import ./Lexer.bend as L

# The laws of Lexer.bend.

# --- Lexer laws --------------------------------------------------------------

law lexes_match_keyword:
  {L.lex("MATCH") == L.lex_ok{[
    T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", 0},
    T.cypher_token{T.token_eof{}, "", 5},
  ]} : L.CypherLexResult}

def lexes_match_keyword():
  {==}

law lexes_arrow_symbol:
  {L.lex("->") == L.lex_ok{[
    T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, "->", 0},
    T.cypher_token{T.token_eof{}, "", 2},
  ]} : L.CypherLexResult}

def lexes_arrow_symbol():
  {==}

law skips_line_comment:
  {L.lex("// hello\nMATCH") == L.lex_ok{[
    T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", 9},
    T.cypher_token{T.token_eof{}, "", 14},
  ]} : L.CypherLexResult}

def skips_line_comment():
  {==}

law lexes_integer_and_float:
  {L.lex("42 3.14") == L.lex_ok{[
    T.cypher_token{T.token_integer{"42"}, "42", 0},
    T.cypher_token{T.token_float{"3.14"}, "3.14", 3},
    T.cypher_token{T.token_eof{}, "", 7},
  ]} : L.CypherLexResult}

def lexes_integer_and_float():
  {==}

law lexes_string_and_parameter:
  {L.lex("'hi' $name") == L.lex_ok{[
    T.cypher_token{T.token_string{"hi"}, "'hi'", 0},
    T.cypher_token{T.token_parameter{"name"}, "$name", 5},
    T.cypher_token{T.token_eof{}, "", 10},
  ]} : L.CypherLexResult}

def lexes_string_and_parameter():
  {==}

law rejects_unterminated_string:
  {L.lex("'oops") == L.lex_error{"unterminated string", 0} : L.CypherLexResult}

def rejects_unterminated_string():
  {==}

law lexes_long_symbols:
  {L.lex(".. --> <--") == L.lex_ok{
    [
      T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, "..", 0},
      T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, "-->", 3},
      T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, "<--", 7},
      T.cypher_token{T.token_eof{}, "", 10},
    ]
  } : L.CypherLexResult}

def lexes_long_symbols():
  {==}

law lexes_byte_array_literal:
  {L.lex("b'Hi'") == L.lex_ok{
    [
      T.cypher_token{T.token_bytes{[72, 105]}, "b'Hi'", 0},
      T.cypher_token{T.token_eof{}, "", 5},
    ]
  } : L.CypherLexResult}

def lexes_byte_array_literal():
  {==}

law lexes_radix_integers:
  {L.lex("0x1F 0o17") == L.lex_ok{[
    T.cypher_token{T.token_integer{"0x1F"}, "0x1F", 0},
    T.cypher_token{T.token_integer{"0o17"}, "0o17", 5},
    T.cypher_token{T.token_eof{}, "", 9},
  ]} : L.CypherLexResult}

def lexes_radix_integers():
  {==}
