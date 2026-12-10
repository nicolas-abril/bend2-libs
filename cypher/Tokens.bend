import Base

# Complete openCypher token model.
#
# This file defines every keyword and symbolic operator used by the language.
# The lexer built on top of it is responsible for source spans, string escapes,
# numeric literals, parameters, comments, and identifier rules.

type CypherKeyword is Data:
  keyword_all{}
  keyword_and{}
  keyword_asc{}
  keyword_ascending{}
  keyword_as{}
  keyword_assert{}
  keyword_begin{}
  keyword_by{}
  keyword_call{}
  keyword_case{}
  keyword_commit{}
  keyword_constraint{}
  keyword_contains{}
  keyword_create{}
  keyword_csv{}
  keyword_cypher{}
  keyword_date{}
  keyword_datetime{}
  keyword_delete{}
  keyword_desc{}
  keyword_descending{}
  keyword_detach{}
  keyword_distinct{}
  keyword_drop{}
  keyword_duration{}
  keyword_else{}
  keyword_end{}
  keyword_ends{}
  keyword_exists{}
  keyword_explain{}
  keyword_false{}
  keyword_foreach{}
  keyword_from{}
  keyword_graph{}
  keyword_if{}
  keyword_in{}
  keyword_index{}
  keyword_is{}
  keyword_join{}
  keyword_key{}
  keyword_limit{}
  keyword_load{}
  keyword_localtime{}
  keyword_localdatetime{}
  keyword_match{}
  keyword_merge{}
  keyword_node{}
  keyword_not{}
  keyword_null{}
  keyword_of{}
  keyword_on{}
  keyword_optional{}
  keyword_or{}
  keyword_order{}
  keyword_periodic{}
  keyword_profile{}
  keyword_rel{}
  keyword_remove{}
  keyword_rename{}
  keyword_return{}
  keyword_rollback{}
  keyword_set{}
  keyword_skip{}
  keyword_start{}
  keyword_starts{}
  keyword_then{}
  keyword_time{}
  keyword_transaction{}
  keyword_true{}
  keyword_union{}
  keyword_unique{}
  keyword_unwind{}
  keyword_use{}
  keyword_when{}
  keyword_where{}
  keyword_with{}
  keyword_xor{}
  keyword_yield{}

type CypherSymbol is Data:
  symbol_lparen{}
  symbol_rparen{}
  symbol_lbracket{}
  symbol_rbracket{}
  symbol_lbrace{}
  symbol_rbrace{}
  symbol_colon{}
  symbol_comma{}
  symbol_dot{}
  symbol_dot_dot{}
  symbol_semicolon{}
  symbol_plus{}
  symbol_minus{}
  symbol_star{}
  symbol_slash{}
  symbol_percent{}
  symbol_caret{}
  symbol_lt{}
  symbol_gt{}
  symbol_eq{}
  symbol_neq{}
  symbol_le{}
  symbol_ge{}
  symbol_arrow_right{}
  symbol_arrow_left{}
  symbol_dash_dash{}
  symbol_pipe{}
  symbol_amp{}
  symbol_dollar{}
  symbol_bang{}

type CypherTokenKind is Data:
  token_keyword{keyword: CypherKeyword}
  token_symbol{symbol: CypherSymbol}
  token_identifier{value: String}
  token_backtick_identifier{value: String}
  token_integer{text: String}
  token_float{text: String}
  token_string{value: String}
  token_bytes{value: List<&2, U32>}
  token_parameter{value: String}
  token_invalid{message: String}
  token_eof{}

type CypherToken is Data:
  cypher_token{
    kind: CypherTokenKind,
    text: String,
    offset: U32,
  }

# --- Keyword table -----------------------------------------------------------

type CypherKeywordEntry is Data:
  cypher_keyword_entry{text: String, keyword: CypherKeyword}

def keyword_entries() -> List<&2, CypherKeywordEntry>:
  [
    cypher_keyword_entry{"ALL", keyword_all{}},
    cypher_keyword_entry{"AND", keyword_and{}},
    cypher_keyword_entry{"ASC", keyword_asc{}},
    cypher_keyword_entry{"ASCENDING", keyword_ascending{}},
    cypher_keyword_entry{"AS", keyword_as{}},
    cypher_keyword_entry{"ASSERT", keyword_assert{}},
    cypher_keyword_entry{"BEGIN", keyword_begin{}},
    cypher_keyword_entry{"BY", keyword_by{}},
    cypher_keyword_entry{"CALL", keyword_call{}},
    cypher_keyword_entry{"CASE", keyword_case{}},
    cypher_keyword_entry{"COMMIT", keyword_commit{}},
    cypher_keyword_entry{"CONSTRAINT", keyword_constraint{}},
    cypher_keyword_entry{"CONTAINS", keyword_contains{}},
    cypher_keyword_entry{"CREATE", keyword_create{}},
    cypher_keyword_entry{"CSV", keyword_csv{}},
    cypher_keyword_entry{"CYPHER", keyword_cypher{}},
    cypher_keyword_entry{"DATE", keyword_date{}},
    cypher_keyword_entry{"DATETIME", keyword_datetime{}},
    cypher_keyword_entry{"DELETE", keyword_delete{}},
    cypher_keyword_entry{"DESC", keyword_desc{}},
    cypher_keyword_entry{"DESCENDING", keyword_descending{}},
    cypher_keyword_entry{"DETACH", keyword_detach{}},
    cypher_keyword_entry{"DISTINCT", keyword_distinct{}},
    cypher_keyword_entry{"DROP", keyword_drop{}},
    cypher_keyword_entry{"DURATION", keyword_duration{}},
    cypher_keyword_entry{"ELSE", keyword_else{}},
    cypher_keyword_entry{"END", keyword_end{}},
    cypher_keyword_entry{"ENDS", keyword_ends{}},
    cypher_keyword_entry{"EXISTS", keyword_exists{}},
    cypher_keyword_entry{"EXPLAIN", keyword_explain{}},
    cypher_keyword_entry{"FALSE", keyword_false{}},
    cypher_keyword_entry{"FOREACH", keyword_foreach{}},
    cypher_keyword_entry{"FROM", keyword_from{}},
    cypher_keyword_entry{"GRAPH", keyword_graph{}},
    cypher_keyword_entry{"IF", keyword_if{}},
    cypher_keyword_entry{"IN", keyword_in{}},
    cypher_keyword_entry{"INDEX", keyword_index{}},
    cypher_keyword_entry{"IS", keyword_is{}},
    cypher_keyword_entry{"JOIN", keyword_join{}},
    cypher_keyword_entry{"KEY", keyword_key{}},
    cypher_keyword_entry{"LIMIT", keyword_limit{}},
    cypher_keyword_entry{"LOAD", keyword_load{}},
    cypher_keyword_entry{"LOCALTIME", keyword_localtime{}},
    cypher_keyword_entry{"LOCALDATETIME", keyword_localdatetime{}},
    cypher_keyword_entry{"MATCH", keyword_match{}},
    cypher_keyword_entry{"MERGE", keyword_merge{}},
    cypher_keyword_entry{"NODE", keyword_node{}},
    cypher_keyword_entry{"NOT", keyword_not{}},
    cypher_keyword_entry{"NULL", keyword_null{}},
    cypher_keyword_entry{"OF", keyword_of{}},
    cypher_keyword_entry{"ON", keyword_on{}},
    cypher_keyword_entry{"OPTIONAL", keyword_optional{}},
    cypher_keyword_entry{"OR", keyword_or{}},
    cypher_keyword_entry{"ORDER", keyword_order{}},
    cypher_keyword_entry{"PERIODIC", keyword_periodic{}},
    cypher_keyword_entry{"PROFILE", keyword_profile{}},
    cypher_keyword_entry{"REL", keyword_rel{}},
    cypher_keyword_entry{"REMOVE", keyword_remove{}},
    cypher_keyword_entry{"RENAME", keyword_rename{}},
    cypher_keyword_entry{"RETURN", keyword_return{}},
    cypher_keyword_entry{"ROLLBACK", keyword_rollback{}},
    cypher_keyword_entry{"SET", keyword_set{}},
    cypher_keyword_entry{"SKIP", keyword_skip{}},
    cypher_keyword_entry{"START", keyword_start{}},
    cypher_keyword_entry{"STARTS", keyword_starts{}},
    cypher_keyword_entry{"THEN", keyword_then{}},
    cypher_keyword_entry{"TIME", keyword_time{}},
    cypher_keyword_entry{"TRANSACTION", keyword_transaction{}},
    cypher_keyword_entry{"TRUE", keyword_true{}},
    cypher_keyword_entry{"UNION", keyword_union{}},
    cypher_keyword_entry{"UNIQUE", keyword_unique{}},
    cypher_keyword_entry{"UNWIND", keyword_unwind{}},
    cypher_keyword_entry{"USE", keyword_use{}},
    cypher_keyword_entry{"WHEN", keyword_when{}},
    cypher_keyword_entry{"WHERE", keyword_where{}},
    cypher_keyword_entry{"WITH", keyword_with{}},
    cypher_keyword_entry{"XOR", keyword_xor{}},
    cypher_keyword_entry{"YIELD", keyword_yield{}},
  ]

def keyword_lookup_go(
  entries: List<&2, CypherKeywordEntry>,
  +word: String,
  same: Bool,
  current: CypherKeyword
) -> Maybe<&2, CypherKeyword>:
  match entries:
    case Nil{}:
      None{}
    case entry <> +rest:
      match rest:
        case Nil{}:
          match same:
            case True{}:
              Some{current}
            case False{}:
              None{}
        case next_entry <> _:
          match next_entry:
            case cypher_keyword_entry{text, keyword}:
              match same:
                case True{}:
                  Some{current}
                case False{}:
                  keyword_lookup_go(rest, word, String.eq(text, word), keyword)

def keyword_from_entries(
  entries: List<&2, CypherKeywordEntry>,
  +upper: String
) -> Maybe<&2, CypherKeyword>:
  match entries:
    case Nil{}:
      None{}
    case cypher_keyword_entry{+word, +keyword} <> _:
      keyword_lookup_go(entries, upper, String.eq(word, upper), keyword)

def keyword_from_text(text: String) -> Maybe<&2, CypherKeyword>:
  +upper = String.to_upper(text)
  keyword_from_entries(keyword_entries(), upper)

# --- Symbol table ------------------------------------------------------------

type CypherSymbolEntry is Data:
  cypher_symbol_entry{text: String, symbol: CypherSymbol}

def symbol_entries() -> List<&2, CypherSymbolEntry>:
  [
    cypher_symbol_entry{"(", symbol_lparen{}},
    cypher_symbol_entry{")", symbol_rparen{}},
    cypher_symbol_entry{"[", symbol_lbracket{}},
    cypher_symbol_entry{"]", symbol_rbracket{}},
    cypher_symbol_entry{"{", symbol_lbrace{}},
    cypher_symbol_entry{"}", symbol_rbrace{}},
    cypher_symbol_entry{":", symbol_colon{}},
    cypher_symbol_entry{",", symbol_comma{}},
    cypher_symbol_entry{".", symbol_dot{}},
    cypher_symbol_entry{"..", symbol_dot_dot{}},
    cypher_symbol_entry{";", symbol_semicolon{}},
    cypher_symbol_entry{"+", symbol_plus{}},
    cypher_symbol_entry{"-", symbol_minus{}},
    cypher_symbol_entry{"*", symbol_star{}},
    cypher_symbol_entry{"/", symbol_slash{}},
    cypher_symbol_entry{"%", symbol_percent{}},
    cypher_symbol_entry{"^", symbol_caret{}},
    cypher_symbol_entry{"<", symbol_lt{}},
    cypher_symbol_entry{">", symbol_gt{}},
    cypher_symbol_entry{"=", symbol_eq{}},
    cypher_symbol_entry{"<>", symbol_neq{}},
    cypher_symbol_entry{"<=", symbol_le{}},
    cypher_symbol_entry{">=", symbol_ge{}},
    cypher_symbol_entry{"->", symbol_arrow_right{}},
    cypher_symbol_entry{"<-", symbol_arrow_left{}},
    cypher_symbol_entry{"-->", symbol_arrow_right{}},
    cypher_symbol_entry{"<--", symbol_arrow_left{}},
    cypher_symbol_entry{"--", symbol_dash_dash{}},
    cypher_symbol_entry{"|", symbol_pipe{}},
    cypher_symbol_entry{"&", symbol_amp{}},
    cypher_symbol_entry{"$", symbol_dollar{}},
    cypher_symbol_entry{"!", symbol_bang{}},
  ]

def symbol_lookup_go(
  entries: List<&2, CypherSymbolEntry>,
  +text: String,
  same: Bool,
  current: CypherSymbol
) -> Maybe<&2, CypherSymbol>:
  match entries:
    case Nil{}:
      None{}
    case entry <> +rest:
      match rest:
        case Nil{}:
          match same:
            case True{}:
              Some{current}
            case False{}:
              None{}
        case next_entry <> _:
          match next_entry:
            case cypher_symbol_entry{word, symbol}:
              match same:
                case True{}:
                  Some{current}
                case False{}:
                  symbol_lookup_go(rest, text, String.eq(word, text), symbol)

def symbol_from_entries(
  entries: List<&2, CypherSymbolEntry>,
  +text: String
) -> Maybe<&2, CypherSymbol>:
  match entries:
    case Nil{}:
      None{}
    case cypher_symbol_entry{+word, +symbol} <> _:
      symbol_lookup_go(entries, text, String.eq(word, text), symbol)

def symbol_from_text(text: String) -> Maybe<&2, CypherSymbol>:
  symbol_from_entries(symbol_entries(), text)

# --- Token fixtures ----------------------------------------------------------

def sample_match_token() -> CypherToken:
  cypher_token{token_keyword{keyword_match{}}, "MATCH", 0}

def sample_arrow_token() -> CypherToken:
  cypher_token{token_symbol{symbol_arrow_right{}}, "->", 10}

def sample_identifier_token() -> CypherToken:
  cypher_token{token_identifier{"person"}, "person", 4}

def sample_eof_token() -> CypherToken:
  cypher_token{token_eof{}, "", 16}

# --- Token laws --------------------------------------------------------------

law keywords_are_case_insensitive:
  {keyword_from_text("match") == Some{keyword_match{}} : Maybe<&2, CypherKeyword>}

def keywords_are_case_insensitive():
  {==}

law non_keyword_identifier_is_not_keyword:
  {keyword_from_text("person") == None{} : Maybe<&2, CypherKeyword>}

def non_keyword_identifier_is_not_keyword():
  {==}

law arrow_symbol_is_classified:
  {symbol_from_text("->") == Some{symbol_arrow_right{}} : Maybe<&2, CypherSymbol>}

def arrow_symbol_is_classified():
  {==}

law unknown_symbol_is_rejected:
  {symbol_from_text("?") == None{} : Maybe<&2, CypherSymbol>}

def unknown_symbol_is_rejected():
  {==}

law sample_tokens_are_inhabited:
  {[
    sample_match_token(),
    sample_identifier_token(),
    sample_arrow_token(),
    sample_eof_token(),
  ] == [
    cypher_token{token_keyword{keyword_match{}}, "MATCH", 0},
    cypher_token{token_identifier{"person"}, "person", 4},
    cypher_token{token_symbol{symbol_arrow_right{}}, "->", 10},
    cypher_token{token_eof{}, "", 16},
  ] : List<&2, CypherToken>}

def sample_tokens_are_inhabited():
  {==}
