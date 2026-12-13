import Base
import ./Tokens.bend as T

# Complete openCypher lexer.
#
# The lexer is total: every input produces either a token stream ending in EOF
# or a positioned lexical error. It covers whitespace, line comments, block
# comments, identifiers, escaped identifiers, numbers, strings, parameters,
# keywords, and every symbolic operator in Tokens.bend.

type CypherCursor is Data:
  cypher_cursor{rest: String, offset: U32}

type CypherTextScan is Data:
  text_ok{text: String, cursor: CypherCursor}
  text_fail{message: String, offset: U32}

type CypherLexResult is Data:
  lex_ok{tokens: List<&2, T.CypherToken>}
  lex_error{message: String, offset: U32}

type CypherLexNext is Data:
  lex_end{offset: U32}
  lex_fail{message: String, offset: U32}
  lex_next{token: T.CypherToken, cursor: CypherCursor}

# --- Cursor helpers ----------------------------------------------------------

def cursor_consume(cursor: CypherCursor, +count: U32) -> CypherCursor:
  match cursor:
    case cypher_cursor{rest, offset}:
      cypher_cursor{
        String.drop(rest, U32.to_nat(count)),
        U32.add(offset, count),
      }

def string_head_char(text: String) -> Char:
  match text:
    case SNil{}:
      ' '
    case SCon{head, _}:
      head

def next_is_digit(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{head, _}:
      Char.is_digit(head)

def next_is_sign(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{+head, _}:
      Bool.or(Char.is_eq(head, '+'), Char.is_eq(head, '-'))

def after_is_digit(text: String) -> Bool:
  next_is_digit(String.drop(text, 1n))

def after_is_sign(text: String) -> Bool:
  next_is_sign(String.drop(text, 1n))

def next_is_backtick(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{head, _}:
      Char.is_eq(head, '`')

# whether text has at least n characters, looking at n of them at most
def string_has(+n: Nat, text: String) -> Bool:
  match n text:
    case 0n _:
      True{}
    case 1n+_ SNil{}:
      False{}
    case 1n+more SCon{_, tail}:
      string_has(more, tail)

# --- Trivia ------------------------------------------------------------------

type CypherTriviaMode is Data:
  trivia_stop{}
  trivia_space{}
  trivia_line{}
  trivia_block{start: U32}

type CypherTriviaResult is Data:
  trivia_ok{cursor: CypherCursor}
  trivia_error{message: String, offset: U32}

def classify_trivia(cursor: CypherCursor) -> CypherTriviaMode:
  match cursor:
    case cypher_cursor{+rest, offset}:
      Bool.pick(
        CypherTriviaMode,
        String.starts_with(rest, "//"),
        trivia_line{},
        Bool.pick(
          CypherTriviaMode,
          String.starts_with(rest, "/*"),
          trivia_block{offset},
          Bool.pick(
            CypherTriviaMode,
            String.is_empty(rest),
            trivia_stop{},
            Bool.pick(
              CypherTriviaMode,
              Char.is_space(string_head_char(rest)),
              trivia_space{},
              trivia_stop{}
            )
          )
        )
      )

def cursor_line_break(cursor: CypherCursor) -> Bool:
  match cursor:
    case cypher_cursor{rest, _}:
      match rest:
        case SNil{}:
          False{}
        case SCon{head, _}:
          Char.is_eq(head, '\n')

def cursor_block_end(cursor: CypherCursor) -> Bool:
  match cursor:
    case cypher_cursor{rest, _}:
      String.starts_with(rest, "*/")

def cursor_offset(cursor: CypherCursor) -> U32:
  match cursor:
    case cypher_cursor{_, offset}:
      offset

def skip_trivia_go(
  +fuel: Nat,
  cursor: CypherCursor,
  mode: CypherTriviaMode,
  line_break: Bool,
  block_end: Bool
) -> CypherTriviaResult:
  match fuel:
    case 0n:
      trivia_error{"trivia fuel exhausted", cursor_offset(cursor)}
    case 1n+next_fuel:
      match cursor:
        case cypher_cursor{rest, _}:
          match rest mode:
            case SNil{} trivia_stop{}:
              trivia_ok{cursor}
            case SCon{_, _} trivia_stop{}:
              trivia_ok{cursor}
            case SNil{} trivia_space{}:
              trivia_ok{cursor}
            case SCon{_, _} trivia_space{}:
              +next = cursor_consume(cursor, 1)
              skip_trivia_go(
                next_fuel,
                next,
                classify_trivia(next),
                cursor_line_break(next),
                cursor_block_end(next)
              )
            case SNil{} trivia_line{}:
              trivia_ok{cursor}
            case SCon{_, _} trivia_line{}:
              match line_break:
                case False{}:
                  +next = cursor_consume(cursor, 1)
                  skip_trivia_go(
                    next_fuel,
                    next,
                    trivia_line{},
                    cursor_line_break(next),
                    cursor_block_end(next)
                  )
                case True{}:
                  +next = cursor_consume(cursor, 1)
                  skip_trivia_go(
                    next_fuel,
                    next,
                    classify_trivia(next),
                    cursor_line_break(next),
                    cursor_block_end(next)
                  )
            case SNil{} trivia_block{start}:
              trivia_error{"unterminated block comment", start}
            case SCon{_, _} trivia_block{start}:
              match block_end:
                case False{}:
                  +next = cursor_consume(cursor, 1)
                  skip_trivia_go(
                    next_fuel,
                    next,
                    trivia_block{start},
                    cursor_line_break(next),
                    cursor_block_end(next)
                  )
                case True{}:
                  +next = cursor_consume(cursor, 2)
                  skip_trivia_go(
                    next_fuel,
                    next,
                    classify_trivia(next),
                    cursor_line_break(next),
                    cursor_block_end(next)
                  )

def cursor_rest(cursor: CypherCursor) -> String:
  match cursor:
    case cypher_cursor{rest, _}:
      rest

def skip_trivia(+cursor: CypherCursor) -> CypherTriviaResult:
  skip_trivia_go(
    # a constant: String.length(rest) here costs O(rest) at every token when
    # compiled (eager), and trivia never outlasts the text
    1073741824n,
    cursor,
    classify_trivia(cursor),
    cursor_line_break(cursor),
    cursor_block_end(cursor)
  )

# --- Character classes -------------------------------------------------------

type CypherCharClass is Data:
  char_ident{}
  char_digit{}
  char_quote{}
  char_backtick{}
  char_dollar{}
  char_symbol{}
  char_other{}

def is_ident_start(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Char.is_eq(c, '_'))

def is_ident_char(+c: Char) -> Bool:
  Bool.or(is_ident_start(c), Char.is_digit(c))

def classify_char(+c: Char) -> CypherCharClass:
  Bool.pick(
    CypherCharClass,
    is_ident_start(c),
    char_ident{},
    Bool.pick(
      CypherCharClass,
      Char.is_digit(c),
      char_digit{},
      Bool.pick(
        CypherCharClass,
        Bool.or(Char.is_eq(c, '\''), Char.is_eq(c, '"')),
        char_quote{},
        Bool.pick(
          CypherCharClass,
          Char.is_eq(c, '`'),
          char_backtick{},
          Bool.pick(
            CypherCharClass,
            Char.is_eq(c, '$'),
            char_dollar{},
            Bool.pick(
              CypherCharClass,
              Maybe.is_some(&2, T.CypherSymbol, T.symbol_from_text(String.from_list([c]))),
              char_symbol{},
              char_other{}
            )
          )
        )
      )
    )
  )

# --- Identifier scanning -----------------------------------------------------

def next_ident_keep(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{head, _}:
      is_ident_char(head)

def finish_text_scan(
  acc: List<&2, Char>,
  rest: String,
  offset: U32
) -> CypherTextScan:
  text_ok{
    String.from_list(List.reverse(&2, Char, acc)),
    cypher_cursor{rest, offset},
  }

def scan_ident_go(
  rest: String,
  keep: Bool,
  +acc: List<&2, Char>,
  +offset: U32
) -> CypherTextScan:
  match rest keep:
    case SNil{} _:
      finish_text_scan(acc, rest, offset)
    case SCon{head, +tail} True{}:
      scan_ident_go(
        tail,
        next_ident_keep(tail),
        head <> acc,
        U32.add(offset, 1)
      )
    case SCon{_, _} False{}:
      finish_text_scan(acc, rest, offset)

def identifier_kind(
  keyword_result: Maybe<&2, T.CypherKeyword>,
  text: String
) -> T.CypherTokenKind:
  match keyword_result:
    case Some{keyword}:
      T.token_keyword{keyword}
    case None{}:
      T.token_identifier{text}

def identifier_scan_result(
  scanned: CypherTextScan,
  start: U32
) -> CypherLexNext:
  match scanned:
    case text_fail{message, offset}:
      lex_fail{message, offset}
    case text_ok{+text, cursor}:
      lex_next{
        T.cypher_token{
          identifier_kind(T.keyword_from_text(text), text),
          text,
          start,
        },
        cursor,
      }

def scan_identifier(cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{rest, +offset}:
      match rest:
        case SNil{}:
          lex_fail{"expected identifier", offset}
        case SCon{head, +tail}:
          identifier_scan_result(
            scan_ident_go(
              tail,
              next_ident_keep(tail),
              [head],
              U32.add(offset, 1)
            ),
            offset
          )

# --- Number scanning ---------------------------------------------------------

type CypherNumberMode is Data:
  number_int{}
  number_frac{}
  number_exp{}
  number_exp_sign{}
  number_exp_digits{}

type CypherNumberChar is Data:
  number_char_digit{}
  number_char_dot{}
  number_char_exp{}
  number_char_sign{}
  number_char_other{}

def is_exp_char(+c: Char) -> Bool:
  Bool.or(Char.is_eq(c, 'e'), Char.is_eq(c, 'E'))

def classify_number_char(+c: Char) -> CypherNumberChar:
  Bool.pick(
    CypherNumberChar,
    Char.is_digit(c),
    number_char_digit{},
    Bool.pick(
      CypherNumberChar,
      Char.is_eq(c, '.'),
      number_char_dot{},
      Bool.pick(
        CypherNumberChar,
        is_exp_char(c),
        number_char_exp{},
        Bool.pick(
          CypherNumberChar,
          Bool.or(Char.is_eq(c, '+'), Char.is_eq(c, '-')),
          number_char_sign{},
          number_char_other{}
        )
      )
    )
  )

def next_number_char(text: String) -> CypherNumberChar:
  match text:
    case SNil{}:
      number_char_other{}
    case SCon{head, _}:
      classify_number_char(head)

def number_is_float(mode: CypherNumberMode) -> Bool:
  match mode:
    case number_int{}:
      False{}
    case _:
      True{}

def finish_number(
  mode: CypherNumberMode,
  acc: List<&2, Char>,
  rest: String,
  offset: U32,
  start: U32
) -> CypherLexNext:
  +text = String.from_list(List.reverse(&2, Char, acc))
  kind = Bool.pick(
    T.CypherTokenKind,
    number_is_float(mode),
    T.token_float{text},
    T.token_integer{text}
  )
  lex_next{
    T.cypher_token{kind, text, start},
    cypher_cursor{rest, offset},
  }

def scan_number_go(
  rest: String,
  mode: CypherNumberMode,
  char_kind: CypherNumberChar,
  next_digit: Bool,
  next_sign: Bool,
  +acc: List<&2, Char>,
  +offset: U32,
  start: U32
) -> CypherLexNext:
  match rest mode char_kind:
    case SNil{} _ _:
      finish_number(mode, acc, rest, offset, start)
    case SCon{head, +tail} number_int{} number_char_digit{}:
      scan_number_go(
        tail,
        number_int{},
        next_number_char(tail),
        after_is_digit(tail),
        after_is_sign(tail),
        head <> acc,
        U32.add(offset, 1),
        start
      )
    case SCon{head, +tail} number_int{} number_char_dot{}:
      match next_digit:
        case True{}:
          scan_number_go(
            tail,
            number_frac{},
            next_number_char(tail),
            after_is_digit(tail),
            after_is_sign(tail),
            head <> acc,
            U32.add(offset, 1),
            start
          )
        case False{}:
          finish_number(mode, acc, rest, offset, start)
    case SCon{head, +tail} number_int{} number_char_exp{}:
      match next_digit next_sign:
        case _ True{}:
          scan_number_go(
            tail,
            number_exp{},
            next_number_char(tail),
            after_is_digit(tail),
            after_is_sign(tail),
            head <> acc,
            U32.add(offset, 1),
            start
          )
        case True{} _:
          scan_number_go(
            tail,
            number_exp{},
            next_number_char(tail),
            after_is_digit(tail),
            after_is_sign(tail),
            head <> acc,
            U32.add(offset, 1),
            start
          )
        case False{} False{}:
          finish_number(mode, acc, rest, offset, start)
    case SCon{_, _} number_int{} _:
      finish_number(mode, acc, rest, offset, start)
    case SCon{head, +tail} number_frac{} number_char_digit{}:
      scan_number_go(
        tail,
        number_frac{},
        next_number_char(tail),
        after_is_digit(tail),
        after_is_sign(tail),
        head <> acc,
        U32.add(offset, 1),
        start
      )
    case SCon{head, +tail} number_frac{} number_char_exp{}:
      match next_digit next_sign:
        case _ True{}:
          scan_number_go(
            tail,
            number_exp{},
            next_number_char(tail),
            after_is_digit(tail),
            after_is_sign(tail),
            head <> acc,
            U32.add(offset, 1),
            start
          )
        case True{} _:
          scan_number_go(
            tail,
            number_exp{},
            next_number_char(tail),
            after_is_digit(tail),
            after_is_sign(tail),
            head <> acc,
            U32.add(offset, 1),
            start
          )
        case False{} False{}:
          finish_number(mode, acc, rest, offset, start)
    case SCon{_, _} number_frac{} _:
      finish_number(mode, acc, rest, offset, start)
    case SCon{head, +tail} number_exp{} number_char_digit{}:
      scan_number_go(
        tail,
        number_exp_digits{},
        next_number_char(tail),
        after_is_digit(tail),
        after_is_sign(tail),
        head <> acc,
        U32.add(offset, 1),
        start
      )
    case SCon{head, +tail} number_exp{} number_char_sign{}:
      scan_number_go(
        tail,
        number_exp_sign{},
        next_number_char(tail),
        after_is_digit(tail),
        after_is_sign(tail),
        head <> acc,
        U32.add(offset, 1),
        start
      )
    case SCon{_, _} number_exp{} _:
      lex_fail{"invalid exponent", offset}
    case SCon{head, +tail} number_exp_sign{} number_char_digit{}:
      scan_number_go(
        tail,
        number_exp_digits{},
        next_number_char(tail),
        after_is_digit(tail),
        after_is_sign(tail),
        head <> acc,
        U32.add(offset, 1),
        start
      )
    case SCon{_, _} number_exp_sign{} _:
      lex_fail{"invalid exponent", offset}
    case SCon{head, +tail} number_exp_digits{} number_char_digit{}:
      scan_number_go(
        tail,
        number_exp_digits{},
        next_number_char(tail),
        after_is_digit(tail),
        after_is_sign(tail),
        head <> acc,
        U32.add(offset, 1),
        start
      )
    case SCon{_, _} number_exp_digits{} _:
      finish_number(mode, acc, rest, offset, start)

# a hexadecimal or octal integer (0x1F, 0o17): its letters and digits, for
# Integer.parse_integer_text to read (or reject). `more`: the next character is
# one of them (a matched parameter: a Bool.pick would scan on to the end of the
# text when compiled, since it evaluates both of its arguments)
def radix_char_next(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{+c, _}:
      Bool.or(Char.is_digit(c), Char.is_alpha(c))

def scan_radix_go(rest: String, more: Bool, +acc: List<&2, Char>, +offset: U32, +start: U32) -> CypherLexNext:
  match rest more:
    case SNil{} _:
      finish_number(number_int{}, acc, SNil{}, offset, start)
    case SCon{+c, +t} True{}:
      scan_radix_go(t, radix_char_next(t), c <> acc, U32.add(offset, 1), start)
    case SCon{+c, +t} False{}:
      finish_number(number_int{}, acc, SCon{c, t}, offset, start)

def radix_mark(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{+c, _}:
      Bool.or(Bool.or(Char.is_eq(c, 'x'), Char.is_eq(c, 'X')), Bool.or(Char.is_eq(c, 'o'), Char.is_eq(c, 'O')))

def scan_number(cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{rest, +offset}:
      match rest:
        case SNil{}:
          lex_fail{"expected number", offset}
        case SCon{+head, +tail}:
          Bool.pick(
            CypherLexNext,
            Bool.and(Char.is_eq(head, '0'), radix_mark(tail)),
            scan_radix_go(tail, radix_char_next(tail), [head], U32.add(offset, 1), offset),
            Bool.pick(
              CypherLexNext,
              Char.is_eq(head, '.'),
              # .5 reads as 0.5: the fraction starts at once
              scan_number_go(
                tail,
                number_frac{},
                next_number_char(tail),
                after_is_digit(tail),
                after_is_sign(tail),
                ['.', '0'],
                U32.add(offset, 1),
                offset
              ),
              scan_number_go(
                tail,
                number_int{},
                next_number_char(tail),
                after_is_digit(tail),
                after_is_sign(tail),
                [head],
                U32.add(offset, 1),
                offset
              )
            )
          )

# --- String scanning ---------------------------------------------------------

type CypherStringChar is Data:
  string_char_quote{}
  string_char_escape{}
  string_char_other{}

def classify_string_char(+c: Char, quote: Char) -> CypherStringChar:
  Bool.pick(
    CypherStringChar,
    Char.is_eq(c, quote),
    string_char_quote{},
    Bool.pick(
      CypherStringChar,
      Char.is_eq(c, '\\'),
      string_char_escape{},
      string_char_other{}
    )
  )

def next_string_char(text: String, quote: Char) -> CypherStringChar:
  match text:
    case SNil{}:
      string_char_other{}
    case SCon{head, _}:
      classify_string_char(head, quote)

def unescape_char(+c: Char) -> Char:
  Bool.pick(
    Char,
    Char.is_eq(c, 'n'),
    '\n',
    Bool.pick(
      Char,
      Char.is_eq(c, 'r'),
      '\r',
      Bool.pick(
        Char,
        Char.is_eq(c, 't'),
        '\t',
        Bool.pick(
          Char,
          Char.is_eq(c, '\\'),
          '\\',
          Bool.pick(
            Char,
            Char.is_eq(c, '\''),
            '\'',
            Bool.pick(
              Char,
              Char.is_eq(c, '"'),
              '"',
              c
            )
          )
        )
      )
    )
  )

def hex_char_is_digit(+c: Char) -> Bool:
  +code = Char.to_u32(c)
  Bool.or(
    Bool.and(U32.is_ge(code, 48), U32.is_le(code, 57)),
    Bool.or(
      Bool.and(U32.is_ge(code, 65), U32.is_le(code, 70)),
      Bool.and(U32.is_ge(code, 97), U32.is_le(code, 102))
    )
  )

def hex_char_value(+c: Char) -> U32:
  +code = Char.to_u32(c)
  Bool.pick(
    U32,
    U32.is_le(code, 57),
    U32.sub(code, 48),
    Bool.pick(U32, U32.is_le(code, 70), U32.sub(code, 55), U32.sub(code, 87))
  )

# The value of the first `count` characters of a text as hex digits.
def hex_prefix_value(+count: Nat, text: String, +acc: U32) -> Maybe<&2, U32>:
  match count:
    case 0n:
      Some{acc}
    case 1n+more:
      match text:
        case SNil{}:
          None{}
        case SCon{+head, tail}:
          Bool.pick(
            Maybe<&2, U32>,
            hex_char_is_digit(head),
            hex_prefix_value(more, tail, U32.add(U32.mul(acc, 16), hex_char_value(head))),
            None{}
          )

def unicode_escape_char(+found: Maybe<&2, U32>) -> Char:
  match found:
    case None{}:
      'u'
    case Some{code}:
      Char.from_u32(code)

# `skip`: characters of a `\uXXXX` escape still to pass over.
def scan_string_go(
  rest: String,
  +skip: Nat,
  +quote: Char,
  escaped: Bool,
  char_kind: CypherStringChar,
  +acc: List<&2, Char>,
  +offset: U32,
  +start: U32
) -> CypherTextScan:
  match rest skip escaped char_kind:
    case SNil{} _ _ _:
      text_fail{"unterminated string", start}
    case SCon{_, +tail} 1n+more _ _:
      scan_string_go(tail, more, quote, False{}, next_string_char(tail, quote), acc, U32.add(offset, 1), start)
    case SCon{+head, +tail} 0n True{} _:
      # one scan of the tail, its arguments chosen by the escape: compiled code
      # evaluates both arguments of a Bool.pick
      +unicode = Char.is_eq(head, 'u')
      Bool.pick(
        CypherTextScan,
        Bool.and(unicode, Bool.not(Maybe.is_some(&2, U32, hex_prefix_value(4n, tail, 0)))),
        text_fail{"invalid unicode literal", start},
        scan_string_go(
          tail,
          Bool.pick(Nat, unicode, 4n, 0n),
          quote,
          False{},
          next_string_char(tail, quote),
          Bool.pick(Char, unicode, unicode_escape_char(hex_prefix_value(4n, tail, 0)), unescape_char(head)) <> acc,
          U32.add(offset, 1),
          start
        )
      )
    case SCon{_, +tail} 0n False{} string_char_quote{}:
      text_ok{
        String.from_list(List.reverse(&2, Char, acc)),
        cypher_cursor{tail, U32.add(offset, 1)},
      }
    case SCon{head, +tail} 0n False{} string_char_escape{}:
      scan_string_go(
        tail,
        0n,
        quote,
        True{},
        next_string_char(tail, quote),
        acc,
        U32.add(offset, 1),
        start
      )
    case SCon{head, +tail} 0n False{} string_char_other{}:
      scan_string_go(
        tail,
        0n,
        quote,
        False{},
        next_string_char(tail, quote),
        head <> acc,
        U32.add(offset, 1),
        start
      )

def string_scan_ok(
  value: String,
  cursor: CypherCursor,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match cursor original:
    case cypher_cursor{_, +next_offset} cypher_cursor{rest, _}:
      raw = String.take(rest, U32.to_nat(U32.sub(next_offset, start)))
      lex_next{
        T.cypher_token{T.token_string{value}, raw, start},
        cursor,
      }

def string_scan_result(
  scanned: CypherTextScan,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match scanned:
    case text_fail{message, offset}:
      lex_fail{message, offset}
    case text_ok{value, cursor}:
      string_scan_ok(value, cursor, original, start)

def scan_string(cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{rest, +offset}:
      match rest:
        case SNil{}:
          lex_fail{"expected string", offset}
        case SCon{+quote, +tail}:
          string_scan_result(
            scan_string_go(
              tail,
              0n,
              quote,
              False{},
              next_string_char(tail, quote),
              Nil{},
              U32.add(offset, 1),
              offset
            ),
            cursor,
            offset
          )

# --- Byte-array literal scanning ---------------------------------------------

def string_bytes_go(
  text: String,
  +acc: List<&2, U32>
) -> List<&2, U32>:
  match text:
    case SNil{}:
      List.reverse(&2, U32, acc)
    case SCon{head, tail}:
      string_bytes_go(tail, Char.to_u32(head) <> acc)

def bytes_scan_ok(
  value: String,
  cursor: CypherCursor,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match cursor original:
    case cypher_cursor{_, +next_offset} cypher_cursor{rest, _}:
      +bytes = string_bytes_go(value, Nil{})
      +raw = String.take(rest, U32.to_nat(U32.sub(next_offset, start)))
      lex_next{
        T.cypher_token{T.token_bytes{bytes}, raw, start},
        cursor,
      }

def bytes_scan_result(
  scanned: CypherLexNext,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match scanned:
    case lex_fail{message, offset}:
      lex_fail{message, offset}
    case lex_next{T.cypher_token{T.token_string{value}, _, _}, cursor}:
      bytes_scan_ok(value, cursor, original, start)
    case _:
      lex_fail{"invalid byte-array literal", start}

def scan_bytes(+cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{_, +offset}:
      bytes_scan_result(
        scan_string(cursor_consume(cursor, 1)),
        cursor,
        offset
      )

def starts_bytes_literal(+text: String) -> Bool:
  Bool.or(
    String.starts_with(text, "b'"),
    String.starts_with(text, "b\"")
  )

# --- Backtick identifier scanning -------------------------------------------

def scan_backtick_go(
  +fuel: Nat,
  rest: String,
  is_backtick: Bool,
  next_backtick: Bool,
  +acc: List<&2, Char>,
  +offset: U32,
  start: U32
) -> CypherTextScan:
  match fuel:
    case 0n:
      text_fail{"escaped identifier fuel exhausted", start}
    case 1n+next_fuel:
      match rest:
        case SNil{}:
          text_fail{"unterminated escaped identifier", start}
        case SCon{head, +tail}:
          match is_backtick:
            case True{}:
              match next_backtick:
                case True{}:
                  +after = String.drop(tail, 1n)
                  scan_backtick_go(
                    next_fuel,
                    after,
                    Char.is_eq(string_head_char(after), '`'),
                    next_is_backtick(String.drop(after, 1n)),
                    head <> acc,
                    U32.add(offset, 2),
                    start
                  )
                case False{}:
                  text_ok{
                    String.from_list(List.reverse(&2, Char, acc)),
                    cypher_cursor{tail, U32.add(offset, 1)},
                  }
            case False{}:
              scan_backtick_go(
                next_fuel,
                tail,
                Char.is_eq(string_head_char(tail), '`'),
                next_is_backtick(String.drop(tail, 1n)),
                head <> acc,
                U32.add(offset, 1),
                start
              )

def backtick_scan_ok(
  value: String,
  cursor: CypherCursor,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match cursor original:
    case cypher_cursor{_, +next_offset} cypher_cursor{rest, _}:
      raw = String.take(rest, U32.to_nat(U32.sub(next_offset, start)))
      lex_next{
        T.cypher_token{T.token_backtick_identifier{value}, raw, start},
        cursor,
      }

def backtick_scan_result(
  scanned: CypherTextScan,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match scanned:
    case text_fail{message, offset}:
      lex_fail{message, offset}
    case text_ok{value, cursor}:
      backtick_scan_ok(value, cursor, original, start)

def scan_backtick(cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{rest, +offset}:
      match rest:
        case SNil{}:
          lex_fail{"expected escaped identifier", offset}
        case SCon{_, +tail}:
          backtick_scan_result(
            scan_backtick_go(
              Nat.add(String.length(tail), 1n),
              tail,
              Char.is_eq(string_head_char(tail), '`'),
              next_is_backtick(String.drop(tail, 1n)),
              Nil{},
              U32.add(offset, 1),
              offset
            ),
            cursor,
            offset
          )

# --- Parameter scanning ------------------------------------------------------

def parameter_scan_ok(
  value: String,
  cursor: CypherCursor,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match cursor original:
    case cypher_cursor{_, +next_offset} cypher_cursor{rest, _}:
      raw = String.take(rest, U32.to_nat(U32.sub(next_offset, start)))
      lex_next{
        T.cypher_token{T.token_parameter{value}, raw, start},
        cursor,
      }

def parameter_scan_result(
  scanned: CypherTextScan,
  original: CypherCursor,
  +start: U32
) -> CypherLexNext:
  match scanned:
    case text_fail{message, offset}:
      lex_fail{message, offset}
    case text_ok{value, cursor}:
      parameter_scan_ok(value, cursor, original, start)

def scan_parameter(cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{rest, +offset}:
      match rest:
        case SNil{}:
          lex_fail{"expected parameter", offset}
        case SCon{_, +tail}:
          match tail:
            case SNil{}:
              lex_fail{"expected parameter name", offset}
            case SCon{head, after}:
              parameter_scan_result(
                scan_ident_go(
                  after,
                  next_ident_keep(after),
                  [head],
                  U32.add(offset, 2)
                ),
                cursor,
                offset
              )

# --- Symbol scanning ---------------------------------------------------------

def scan_symbol_one(
  cursor: CypherCursor,
  result: Maybe<&2, T.CypherSymbol>
) -> CypherLexNext:
  match cursor:
    case cypher_cursor{+rest, +offset}:
      match result:
        case Some{symbol}:
          text = String.take(rest, 1n)
          lex_next{
            T.cypher_token{T.token_symbol{symbol}, text, offset},
            cursor_consume(cursor, 1),
          }
        case None{}:
          lex_fail{"unknown symbol", offset}

def scan_symbol_two(
  cursor: CypherCursor,
  result: Maybe<&2, T.CypherSymbol>
) -> CypherLexNext:
  match cursor:
    case cypher_cursor{+rest, +offset}:
      match result:
        case Some{symbol}:
          text = String.take(rest, 2n)
          lex_next{
            T.cypher_token{T.token_symbol{symbol}, text, offset},
            cursor_consume(cursor, 2),
          }
        case None{}:
          scan_symbol_one(cursor, T.symbol_from_text(String.take(rest, 1n)))

def scan_symbol_choose(
  long_enough: Bool,
  +cursor: CypherCursor,
  +rest: String
) -> CypherLexNext:
  match long_enough:
    case True{}:
      scan_symbol_two(cursor, T.symbol_from_text(String.take(rest, 2n)))
    case False{}:
      scan_symbol_one(cursor, T.symbol_from_text(String.take(rest, 1n)))

def scan_symbol_three(
  cursor: CypherCursor,
  result: Maybe<&2, T.CypherSymbol>
) -> CypherLexNext:
  match cursor:
    case cypher_cursor{+rest, +offset}:
      match result:
        case Some{symbol}:
          text = String.take(rest, 3n)
          lex_next{
            T.cypher_token{T.token_symbol{symbol}, text, offset},
            cursor_consume(cursor, 3),
          }
        case None{}:
          scan_symbol_choose(
            string_has(2n, rest),
            cursor,
            rest
          )

def scan_symbol_choose_three(
  long_enough: Bool,
  +cursor: CypherCursor,
  +rest: String
) -> CypherLexNext:
  match long_enough:
    case True{}:
      scan_symbol_three(cursor, T.symbol_from_text(String.take(rest, 3n)))
    case False{}:
      scan_symbol_choose(
        string_has(2n, rest),
        cursor,
        rest
      )

def scan_symbol(cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{+rest, _}:
      scan_symbol_choose_three(
        string_has(3n, rest),
        cursor,
        rest
      )

# --- Token dispatch ----------------------------------------------------------

def scan_token_class(
  class: CypherCharClass,
  cursor: CypherCursor
) -> CypherLexNext:
  match class:
    case char_ident{}:
      scan_identifier(cursor)
    case char_digit{}:
      scan_number(cursor)
    case char_quote{}:
      scan_string(cursor)
    case char_backtick{}:
      scan_backtick(cursor)
    case char_dollar{}:
      scan_parameter(cursor)
    case char_symbol{}:
      scan_symbol(cursor)
    case char_other{}:
      match cursor:
        case cypher_cursor{_, offset}:
          lex_fail{"invalid character", offset}

# a match, not a Bool.pick: compiled code evaluates both arguments of a pick,
# and scan_bytes would scan the rest of the text at every token
def scan_token_kind(bytes: Bool, +class: CypherCharClass, +cursor: CypherCursor) -> CypherLexNext:
  match bytes:
    case True{}:
      scan_bytes(cursor)
    case False{}:
      scan_token_class(class, cursor)

def scan_token(cursor: CypherCursor) -> CypherLexNext:
  match cursor:
    case cypher_cursor{+rest, +offset}:
      match rest:
        case SNil{}:
          lex_end{offset}
        case SCon{+head, _}:
          scan_token_kind(
            starts_bytes_literal(rest),
            # a '.' before a digit starts a float (.5, .1e-5)
            Bool.pick(CypherCharClass, Bool.and(Char.is_eq(head, '.'), after_is_digit(rest)), char_digit{}, classify_char(head)),
            cursor
          )

# --- Lexer driver ------------------------------------------------------------

def lex_after_trivia(result: CypherTriviaResult) -> CypherLexNext:
  match result:
    case trivia_error{message, offset}:
      lex_fail{message, offset}
    case trivia_ok{cursor}:
      scan_token(cursor)

def lex_next(cursor: CypherCursor) -> CypherLexNext:
  lex_after_trivia(skip_trivia(cursor))

def lex_go(
  +fuel: Nat,
  next: CypherLexNext,
  +acc: List<&2, T.CypherToken>
) -> CypherLexResult:
  match fuel:
    case 0n:
      lex_error{"lexer fuel exhausted", 0}
    case 1n+next_fuel:
      match next:
        case lex_fail{message, offset}:
          lex_error{message, offset}
        case lex_end{offset}:
          eof : T.CypherToken = T.cypher_token{T.token_eof{}, "", offset}
          lex_ok{List.reverse(&2, T.CypherToken, eof <> acc)}
        case lex_next{token, cursor}:
          lex_go(next_fuel, lex_next(cursor), token <> acc)

def lex(+text: String) -> CypherLexResult:
  lex_go(Nat.add(String.length(text), 1n), lex_next(cypher_cursor{text, 0}), Nil{})

# --- Lexer laws --------------------------------------------------------------

law lexes_match_keyword:
  {lex("MATCH") == lex_ok{[
    T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", 0},
    T.cypher_token{T.token_eof{}, "", 5},
  ]} : CypherLexResult}

def lexes_match_keyword():
  {==}

law lexes_arrow_symbol:
  {lex("->") == lex_ok{[
    T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, "->", 0},
    T.cypher_token{T.token_eof{}, "", 2},
  ]} : CypherLexResult}

def lexes_arrow_symbol():
  {==}

law skips_line_comment:
  {lex("// hello\nMATCH") == lex_ok{[
    T.cypher_token{T.token_keyword{T.keyword_match{}}, "MATCH", 9},
    T.cypher_token{T.token_eof{}, "", 14},
  ]} : CypherLexResult}

def skips_line_comment():
  {==}

law lexes_integer_and_float:
  {lex("42 3.14") == lex_ok{[
    T.cypher_token{T.token_integer{"42"}, "42", 0},
    T.cypher_token{T.token_float{"3.14"}, "3.14", 3},
    T.cypher_token{T.token_eof{}, "", 7},
  ]} : CypherLexResult}

def lexes_integer_and_float():
  {==}

law lexes_string_and_parameter:
  {lex("'hi' $name") == lex_ok{[
    T.cypher_token{T.token_string{"hi"}, "'hi'", 0},
    T.cypher_token{T.token_parameter{"name"}, "$name", 5},
    T.cypher_token{T.token_eof{}, "", 10},
  ]} : CypherLexResult}

def lexes_string_and_parameter():
  {==}

law rejects_unterminated_string:
  {lex("'oops") == lex_error{"unterminated string", 0} : CypherLexResult}

def rejects_unterminated_string():
  {==}

law lexes_long_symbols:
  {lex(".. --> <--") == lex_ok{
    [
      T.cypher_token{T.token_symbol{T.symbol_dot_dot{}}, "..", 0},
      T.cypher_token{T.token_symbol{T.symbol_arrow_right{}}, "-->", 3},
      T.cypher_token{T.token_symbol{T.symbol_arrow_left{}}, "<--", 7},
      T.cypher_token{T.token_eof{}, "", 10},
    ]
  } : CypherLexResult}

def lexes_long_symbols():
  {==}

law lexes_byte_array_literal:
  {lex("b'Hi'") == lex_ok{
    [
      T.cypher_token{T.token_bytes{[72, 105]}, "b'Hi'", 0},
      T.cypher_token{T.token_eof{}, "", 5},
    ]
  } : CypherLexResult}

def lexes_byte_array_literal():
  {==}

law lexes_radix_integers:
  {lex("0x1F 0o17") == lex_ok{[
    T.cypher_token{T.token_integer{"0x1F"}, "0x1F", 0},
    T.cypher_token{T.token_integer{"0o17"}, "0o17", 5},
    T.cypher_token{T.token_eof{}, "", 9},
  ]} : CypherLexResult}

def lexes_radix_integers():
  {==}
