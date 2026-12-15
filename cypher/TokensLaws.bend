import Base
import ./Tokens.bend as T

# The laws of Tokens.bend.

# --- Token fixtures ----------------------------------------------------------

def sample_match_token() -> T.CypherToken:
  T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", 0}

def sample_arrow_token() -> T.CypherToken:
  T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, "->", 10}

def sample_identifier_token() -> T.CypherToken:
  T.cypher_token{T.token_identifier{"person"}, "person", 4}

def sample_eof_token() -> T.CypherToken:
  T.cypher_token{T.token_eof{}, "", 16}

# --- Token laws --------------------------------------------------------------

law keywords_are_case_insensitive:
  {T.keyword_from_text("match") == Some{T.keyword_match{}} : Maybe<&2, T.CypherKeyword>}

def keywords_are_case_insensitive():
  {==}

law non_keyword_identifier_is_not_keyword:
  {T.keyword_from_text("person") == None{} : Maybe<&2, T.CypherKeyword>}

def non_keyword_identifier_is_not_keyword():
  {==}

law arrow_symbol_is_classified:
  {T.symbol_from_text("->") == Some{T.symbol_arrow_right{}} : Maybe<&2, T.CypherSymbol>}

def arrow_symbol_is_classified():
  {==}

law unknown_symbol_is_rejected:
  {T.symbol_from_text("?") == None{} : Maybe<&2, T.CypherSymbol>}

def unknown_symbol_is_rejected():
  {==}

law sample_tokens_are_inhabited:
  {[
    sample_match_token(),
    sample_identifier_token(),
    sample_arrow_token(),
    sample_eof_token(),
  ] == [
    T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", 0},
    T.cypher_token{T.token_identifier{"person"}, "person", 4},
    T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, "->", 10},
    T.cypher_token{T.token_eof{}, "", 16},
  ] : List<&2, T.CypherToken>}

def sample_tokens_are_inhabited():
  {==}
