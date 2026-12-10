import Base
import ./Float64.bend as FL
import ./Ast.bend as A

type DateParts is Data:
  date_parts{year: U32, month: U32, day: U32}

# --- Small helpers -----------------------------------------------------------

def digit_u32(c: Char) -> U32:
  U32.sub(Char.to_u32(c), Char.to_u32('0'))

def is_digit_char(+c: Char) -> Bool:
  Bool.and(U32.is_ge(Char.to_u32(c), Char.to_u32('0')), U32.is_le(Char.to_u32(c), Char.to_u32('9')))

def parse_u32_go(+text: String, +acc: U32) -> Maybe<&2, U32>:
  match text:
    case SNil{}:
      Some{acc}
    case SCon{head, tail}:
      Bool.pick(
        Maybe<&2, U32>,
        is_digit_char(head),
        parse_u32_go(tail, U32.add(U32.mul(acc, 10), digit_u32(head))),
        None{}
      )

def parse_u32_text(+text: String) -> Maybe<&2, U32>:
  match text:
    case SNil{}:
      None{}
    case SCon{head, tail}:
      Bool.pick(
        Maybe<&2, U32>,
        is_digit_char(head),
        parse_u32_go(tail, digit_u32(head)),
        None{}
      )

def pad2(+n: U32) -> String:
  +s = U32.show(n)
  Bool.pick(String, Nat.is_ge(String.length(s), 2n), s, String.append("0", s))

def pad4(+n: U32) -> String:
  +s = U32.show(n)
  +len = String.length(s)
  Bool.pick(String, Nat.is_ge(len, 4n), s,
    Bool.pick(String, Nat.is_eq(len, 3n), String.append("0", s),
      Bool.pick(String, Nat.is_eq(len, 2n), String.append("00", s),
        String.append("000", s))))

def is_leap(+year: U32) -> Bool:
  +rem4 = U32.mod(year, 4)
  +rem100 = U32.mod(year, 100)
  +rem400 = U32.mod(year, 400)
  Bool.or(U32.is_eq(rem400, 0), Bool.and(U32.is_eq(rem4, 0), Bool.not(U32.is_eq(rem100, 0))))

def days_in_month(+year: U32, +month: U32) -> U32:
  match month:
    case 1: 31
    case 2: Bool.pick(U32, is_leap(year), 29, 28)
    case 3: 31
    case 4: 30
    case 5: 31
    case 6: 30
    case 7: 31
    case 8: 31
    case 9: 30
    case 10: 31
    case 11: 30
    case 12: 31
    case _: 0

def days_before_month(+year: U32, +month: U32) -> U32:
  match month:
    case 1: 0
    case 2: 31
    case 3: Bool.pick(U32, is_leap(year), 60, 59)
    case 4: Bool.pick(U32, is_leap(year), 91, 90)
    case 5: Bool.pick(U32, is_leap(year), 121, 120)
    case 6: Bool.pick(U32, is_leap(year), 152, 151)
    case 7: Bool.pick(U32, is_leap(year), 182, 181)
    case 8: Bool.pick(U32, is_leap(year), 213, 212)
    case 9: Bool.pick(U32, is_leap(year), 244, 243)
    case 10: Bool.pick(U32, is_leap(year), 274, 273)
    case 11: Bool.pick(U32, is_leap(year), 305, 304)
    case 12: Bool.pick(U32, is_leap(year), 335, 334)
    case _: 0

# --- Date string parsing (YYYY-MM-DD prefix) ---------------------------------

def finish_date_parse3(+y: U32, +m: U32, +d_opt: Maybe<&2, U32>) -> Maybe<&2, DateParts>:
  match d_opt:
    case None{}:
      None{}
    case Some{d}:
      Some{date_parts{y, m, d}}

def finish_date_parse2(+y: U32, +m_opt: Maybe<&2, U32>, +day_s: String) -> Maybe<&2, DateParts>:
  match m_opt:
    case None{}:
      None{}
    case Some{m}:
      finish_date_parse3(y, m, parse_u32_text(day_s))

def finish_date_parse1(+y_opt: Maybe<&2, U32>, +month_s: String, +day_s: String) -> Maybe<&2, DateParts>:
  match y_opt:
    case None{}:
      None{}
    case Some{y}:
      finish_date_parse2(y, parse_u32_text(month_s), day_s)

def finish_date_parse(+year_s: String, +month_s: String, +day_s: String) -> Maybe<&2, DateParts>:
  finish_date_parse1(parse_u32_text(year_s), month_s, day_s)

def parse_date_after_day(+text: String, +year_s: String, +month_s: String, +day_acc: String) -> Maybe<&2, DateParts>:
  match text:
    case SNil{}:
      finish_date_parse(year_s, month_s, day_acc)
    case SCon{c, tail}:
      Bool.pick(
        Maybe<&2, DateParts>,
        is_digit_char(c),
        parse_date_after_day(tail, year_s, month_s, String.append(day_acc, String.from_list([c]))),
        finish_date_parse(year_s, month_s, day_acc)
      )

def parse_date_after_month(+text: String, +year_s: String, +month_acc: String) -> Maybe<&2, DateParts>:
  match text:
    case SNil{}:
      None{}
    case SCon{'-', tail}:
      parse_date_after_day(tail, year_s, month_acc, "")
    case SCon{c, tail}:
      Bool.pick(
        Maybe<&2, DateParts>,
        is_digit_char(c),
        parse_date_after_month(tail, year_s, String.append(month_acc, String.from_list([c]))),
        None{}
      )

def parse_date_after_year(+text: String, +year_acc: String) -> Maybe<&2, DateParts>:
  match text:
    case SNil{}:
      None{}
    case SCon{'-', tail}:
      parse_date_after_month(tail, year_acc, "")
    case SCon{c, tail}:
      Bool.pick(
        Maybe<&2, DateParts>,
        is_digit_char(c),
        parse_date_after_year(tail, String.append(year_acc, String.from_list([c]))),
        None{}
      )

def parse_date_string(+text: String) -> Maybe<&2, DateParts>:
  match text:
    case SNil{}:
      None{}
    case SCon{c, tail}:
      Bool.pick(
        Maybe<&2, DateParts>,
        is_digit_char(c),
        parse_date_after_year(tail, String.from_list([c])),
        None{}
      )

# --- Civil/ISO day math (positive years) -------------------------------------

def days_from_civil(+y: U32, +m: U32, +d: U32) -> U32:
  # Howard Hinnant, returns days since 1970-01-01 epoch shifted to unsigned
  # use signed-like arithmetic via U32 with offset
  +y_adj = Bool.pick(U32, U32.is_le(m, 2), U32.sub(y, 1), y)
  +era = U32.div(y_adj, 400)
  +yoe = U32.sub(y_adj, U32.mul(era, 400))
  +doy = U32.add(U32.div(U32.add(U32.mul(153, Bool.pick(U32, U32.is_gt(m, 2), U32.sub(m, 3), U32.add(m, 9))), 2), 5), U32.sub(d, 1))
  +doe = U32.sub(U32.add(U32.add(U32.mul(yoe, 365), U32.div(yoe, 4)), doy), U32.div(yoe, 100))
  +doe = U32.add(doe, U32.div(yoe, 400))
  # days since 0000-03-01
  U32.add(U32.mul(era, 146097), doe)

def civil_from_days(+z: U32) -> DateParts:
  +era = U32.div(z, 146097)
  +doe = U32.sub(z, U32.mul(era, 146097))
  +yoe = U32.div(U32.sub(U32.add(U32.sub(doe, U32.div(doe, 1460)), U32.div(doe, 36524)), U32.div(doe, 146096)), 365)
  +y0 = U32.add(yoe, U32.mul(era, 400))
  +doy = U32.sub(doe, U32.sub(U32.add(U32.mul(365, yoe), U32.div(yoe, 4)), U32.div(yoe, 100)))
  +mp = U32.div(U32.add(U32.mul(5, doy), 2), 153)
  +d = U32.add(U32.sub(doy, U32.div(U32.add(U32.mul(153, mp), 2), 5)), 1)
  +m = Bool.pick(U32, U32.is_lt(mp, 10), U32.add(mp, 3), U32.sub(mp, 9))
  +y = Bool.pick(U32, U32.is_le(m, 2), U32.add(y0, 1), y0)
  date_parts{y, m, d}

def month_dow_offset(+m: U32) -> U32:
  match m:
    case 1: 0
    case 2: 3
    case 3: 2
    case 4: 5
    case 5: 0
    case 6: 3
    case 7: 5
    case 8: 1
    case 9: 4
    case 10: 6
    case 11: 2
    case 12: 4
    case _: 0

def iso_dow_from_civil(+y: U32, +m: U32, +d: U32) -> U32:
  # Tomohiko Sakamoto / common algorithm, returns Mon=1..Sun=7
  +yy = Bool.pick(U32, U32.is_lt(m, 3), U32.sub(y, 1), y)
  +a = U32.add(U32.add(U32.add(U32.add(yy, U32.div(yy, 4)), U32.div(yy, 400)), d), month_dow_offset(m))
  +dow0 = U32.mod(U32.add(U32.sub(U32.mod(a, 7), U32.mod(U32.div(yy, 100), 7)), 7), 7)
  Bool.pick(U32, U32.is_eq(dow0, 0), 7, dow0)

def iso_week_from_thu_parts(+p: DateParts, +thu_z: U32, +dow: U32) -> DateParts:
  match p:
    case date_parts{wy, _, _}:
      +jan4 = days_from_civil(wy, 1, 4)
      +jan4_dow = iso_dow_from_civil(wy, 1, 4)
      +week1_mon = Bool.pick(U32, U32.is_ge(jan4, U32.sub(jan4_dow, 1)), U32.sub(jan4, U32.sub(jan4_dow, 1)), 0)
      +week = U32.add(U32.div(U32.sub(thu_z, week1_mon), 7), 1)
      date_parts{wy, week, dow}

def iso_week_from_thu(+thu_z: U32, +dow: U32) -> DateParts:
  iso_week_from_thu_parts(civil_from_days(thu_z), thu_z, dow)

def iso_week_date_parts(+y: U32, +m: U32, +d: U32) -> DateParts:
  +z = days_from_civil(y, m, d)
  +dow = iso_dow_from_civil(y, m, d)
  +thu_z = Bool.pick(U32, U32.is_ge(dow, 4), U32.sub(z, U32.sub(dow, 4)), U32.add(z, U32.sub(4, dow)))
  iso_week_from_thu(thu_z, dow)

def format_date(+y: U32, +m: U32, +d: U32) -> String:
  String.append(pad4(y), String.append("-", String.append(pad2(m), String.append("-", pad2(d)))))

# --- Time helpers ------------------------------------------------------------

type TimeParts is Data:
  time_parts{hour: U32, minute: U32, second: U32, nanos: U32}

def pad3(+n: U32) -> String:
  +s = U32.show(n)
  +len = String.length(s)
  Bool.pick(String, Nat.is_ge(len, 3n), s,
    Bool.pick(String, Nat.is_eq(len, 2n), String.append("0", s),
      String.append("00", s)))

def pad6(+n: U32) -> String:
  +s = U32.show(n)
  +len = String.length(s)
  Bool.pick(String, Nat.is_ge(len, 6n), s,
    Bool.pick(String, Nat.is_eq(len, 5n), String.append("0", s),
      Bool.pick(String, Nat.is_eq(len, 4n), String.append("00", s),
        Bool.pick(String, Nat.is_eq(len, 3n), String.append("000", s),
          Bool.pick(String, Nat.is_eq(len, 2n), String.append("0000", s),
            String.append("00000", s))))))

def pad9(+n: U32) -> String:
  +s = U32.show(n)
  +len = String.length(s)
  Bool.pick(String, Nat.is_ge(len, 9n), s,
    Bool.pick(String, Nat.is_eq(len, 8n), String.append("0", s),
      Bool.pick(String, Nat.is_eq(len, 7n), String.append("00", s),
        Bool.pick(String, Nat.is_eq(len, 6n), String.append("000", s),
          Bool.pick(String, Nat.is_eq(len, 5n), String.append("0000", s),
            Bool.pick(String, Nat.is_eq(len, 4n), String.append("00000", s),
              Bool.pick(String, Nat.is_eq(len, 3n), String.append("000000", s),
                Bool.pick(String, Nat.is_eq(len, 2n), String.append("0000000", s),
                  String.append("00000000", s)))))))))

def format_nanos(+n: U32) -> String:
  Bool.pick(String, U32.is_eq(n, 0), "",
    Bool.pick(String, U32.is_eq(U32.mod(n, 1000000), 0),
      String.append(".", pad3(U32.div(n, 1000000))),
      Bool.pick(String, U32.is_eq(U32.mod(n, 1000), 0),
        String.append(".", pad6(U32.div(n, 1000))),
        String.append(".", pad9(n)))))

def format_time(+h: U32, +m: U32, +s: U32, +nanos: U32) -> String:
  Bool.pick(String, Bool.and(U32.is_eq(s, 0), U32.is_eq(nanos, 0)),
    String.append(pad2(h), String.append(":", pad2(m))),
    String.append(pad2(h), String.append(":", String.append(pad2(m),
      String.append(":", String.append(pad2(s), format_nanos(nanos)))))))

def format_time_parts(+secs: U32, +nanos: U32) -> String:
  format_time(U32.div(secs, 3600), U32.div(U32.mod(secs, 3600), 60), U32.mod(secs, 60), nanos)

def scale_nanos(+acc: U32, +digits: U32) -> U32:
  match digits:
    case 0: 0
    case 1: U32.mul(acc, 100000000)
    case 2: U32.mul(acc, 10000000)
    case 3: U32.mul(acc, 1000000)
    case 4: U32.mul(acc, 100000)
    case 5: U32.mul(acc, 10000)
    case 6: U32.mul(acc, 1000)
    case 7: U32.mul(acc, 100)
    case 8: U32.mul(acc, 10)
    case 9: acc
    case _: acc

def parse_frac_nanos_go(+text: String, +acc: U32, +digits: U32) -> U32:
  match text:
    case SNil{}:
      scale_nanos(acc, digits)
    case SCon{c, tail}:
      Bool.pick(U32, is_digit_char(c),
        Bool.pick(U32, U32.is_ge(digits, 9), scale_nanos(acc, digits),
          parse_frac_nanos_go(tail, U32.add(U32.mul(acc, 10), digit_u32(c)), U32.add(digits, 1))),
        scale_nanos(acc, digits))

def finish_time_hms_opt(+h: U32, +m: U32, +s_opt: Maybe<&2, U32>, +nanos: U32) -> Maybe<&2, TimeParts>:
  match s_opt:
    case Some{sec}: Some{time_parts{h, m, sec, nanos}}
    case None{}: Some{time_parts{h, m, 0, nanos}}

def finish_time_hms(+h: U32, +m: U32, +s_s: String, +nanos: U32) -> Maybe<&2, TimeParts>:
  finish_time_hms_opt(h, m, parse_u32_text(s_s), nanos)

def parse_time_sec(+text: String, +h: U32, +m: U32, +acc: String) -> Maybe<&2, TimeParts>:
  match text:
    case SNil{}:
      finish_time_hms(h, m, acc, 0)
    case SCon{'.', tail}:
      finish_time_hms(h, m, acc, parse_frac_nanos_go(tail, 0, 0))
    case SCon{c, tail}:
      Bool.pick(Maybe<&2, TimeParts>, is_digit_char(c),
        parse_time_sec(tail, h, m, String.append(acc, String.from_list([c]))),
        finish_time_hms(h, m, acc, 0))

def finish_time_hm_opt(+h: U32, +m_opt: Maybe<&2, U32>) -> Maybe<&2, TimeParts>:
  match m_opt:
    case Some{m}: Some{time_parts{h, m, 0, 0}}
    case None{}: Some{time_parts{h, 0, 0, 0}}

def finish_time_hm(+h: U32, +m_s: String) -> Maybe<&2, TimeParts>:
  finish_time_hm_opt(h, parse_u32_text(m_s))

def finish_time_hm_sec_opt(+h: U32, +m_opt: Maybe<&2, U32>, +tail: String) -> Maybe<&2, TimeParts>:
  match m_opt:
    case None{}: None{}
    case Some{m}: parse_time_sec(tail, h, m, "")

def finish_time_hm_sec(+h: U32, +m_s: String, +tail: String) -> Maybe<&2, TimeParts>:
  finish_time_hm_sec_opt(h, parse_u32_text(m_s), tail)

def finish_time_hm_frac_opt(+h: U32, +m_opt: Maybe<&2, U32>, +tail: String) -> Maybe<&2, TimeParts>:
  match m_opt:
    case None{}: None{}
    case Some{m}: Some{time_parts{h, m, 0, parse_frac_nanos_go(tail, 0, 0)}}

def finish_time_hm_frac(+h: U32, +m_s: String, +tail: String) -> Maybe<&2, TimeParts>:
  finish_time_hm_frac_opt(h, parse_u32_text(m_s), tail)

def parse_time_min(+text: String, +h: U32, +acc: String) -> Maybe<&2, TimeParts>:
  match text:
    case SNil{}:
      finish_time_hm(h, acc)
    case SCon{':', tail}:
      finish_time_hm_sec(h, acc, tail)
    case SCon{'.', tail}:
      finish_time_hm_frac(h, acc, tail)
    case SCon{c, tail}:
      Bool.pick(Maybe<&2, TimeParts>, is_digit_char(c),
        parse_time_min(tail, h, String.append(acc, String.from_list([c]))),
        finish_time_hm(h, acc))

def parse_time_after_hour(+text: String, +h: U32) -> Maybe<&2, TimeParts>:
  match text:
    case SNil{}:
      Some{time_parts{h, 0, 0, 0}}
    case SCon{':', tail}:
      parse_time_min(tail, h, "")
    case _:
      Some{time_parts{h, 0, 0, 0}}

def finish_time_h_only_opt(+h_opt: Maybe<&2, U32>) -> Maybe<&2, TimeParts>:
  match h_opt:
    case Some{h}: Some{time_parts{h, 0, 0, 0}}
    case None{}: None{}

def finish_time_h_only(+h_s: String) -> Maybe<&2, TimeParts>:
  finish_time_h_only_opt(parse_u32_text(h_s))

def finish_time_h_colon_opt(+h_opt: Maybe<&2, U32>, +tail: String) -> Maybe<&2, TimeParts>:
  match h_opt:
    case Some{h}: parse_time_min(tail, h, "")
    case None{}: None{}

def finish_time_h_colon(+h_s: String, +tail: String) -> Maybe<&2, TimeParts>:
  finish_time_h_colon_opt(parse_u32_text(h_s), tail)

def finish_time_h_frac_opt(+h_opt: Maybe<&2, U32>, +tail: String) -> Maybe<&2, TimeParts>:
  match h_opt:
    case Some{h}: Some{time_parts{h, 0, 0, parse_frac_nanos_go(tail, 0, 0)}}
    case None{}: None{}

def finish_time_h_frac(+h_s: String, +tail: String) -> Maybe<&2, TimeParts>:
  finish_time_h_frac_opt(parse_u32_text(h_s), tail)

def parse_time_h(+text: String, +acc: String) -> Maybe<&2, TimeParts>:
  match text:
    case SNil{}:
      finish_time_h_only(acc)
    case SCon{':', tail}:
      finish_time_h_colon(acc, tail)
    case SCon{'.', tail}:
      finish_time_h_frac(acc, tail)
    case SCon{c, tail}:
      Bool.pick(Maybe<&2, TimeParts>, is_digit_char(c),
        parse_time_h(tail, String.append(acc, String.from_list([c]))),
        finish_time_h_only(acc))

def parse_time_string(+text: String) -> Maybe<&2, TimeParts>:
  parse_time_h(text, "")

def format_from_parts(+p: DateParts) -> String:
  match p:
    case date_parts{ry, rm, rd}:
      format_date(ry, rm, rd)

def date_from_ordinal(+y: U32, +od: U32) -> String:
  format_from_parts(civil_from_days(U32.add(days_from_civil(y, 1, 1), U32.sub(od, 1))))

def date_from_quarter(+y: U32, +q: U32, +doq: U32) -> String:
  +m = U32.add(U32.mul(U32.sub(q, 1), 3), 1)
  format_from_parts(civil_from_days(U32.add(days_from_civil(y, m, 1), U32.sub(doq, 1))))

def date_from_week(+y: U32, +w: U32, +dow: U32) -> String:
  +jan4 = days_from_civil(y, 1, 4)
  +jan4_dow = iso_dow_from_civil(y, 1, 4)
  +week1_mon = Bool.pick(U32, U32.is_ge(jan4, U32.sub(jan4_dow, 1)), U32.sub(jan4, U32.sub(jan4_dow, 1)), 0)
  format_from_parts(civil_from_days(U32.add(U32.add(week1_mon, U32.mul(U32.sub(w, 1), 7)), U32.sub(dow, 1))))

def date_from_year_month(+y: U32, +m_opt: Maybe<&2, U32>, +d_opt: Maybe<&2, U32>) -> Maybe<&2, String>:
  match m_opt:
    case None{}:
      Some{format_date(y, 1, 1)}
    case Some{m}:
      match d_opt:
        case None{}:
          Some{format_date(y, m, 1)}
        case Some{d}:
          Some{format_date(y, m, d)}

def date_from_week_dow(+y: U32, +w: U32, +dow_opt: Maybe<&2, U32>) -> Maybe<&2, String>:
  match dow_opt:
    case Some{dow}:
      Some{date_from_week(y, w, dow)}
    case None{}:
      Some{date_from_week(y, w, 1)}

def date_from_quarter_doq(+y: U32, +q: U32, +doq_opt: Maybe<&2, U32>) -> Maybe<&2, String>:
  match doq_opt:
    case Some{doq}:
      Some{date_from_quarter(y, q, doq)}
    case None{}:
      Some{date_from_quarter(y, q, 1)}

def value_as_u32(+v: A.CypherValue) -> Maybe<&2, U32>:
  match v:
    case A.cypher_integer{n}:
      Some{n}
    case _:
      None{}

def value_as_f32(+v: A.CypherValue) -> Maybe<&2, FL.F64>:
  match v:
    case A.cypher_integer{n}:
      Some{FL.from_u32(n)}
    case A.cypher_negative_integer{n}:
      Some{FL.sub(FL.F64{0, 0}, FL.from_u32(n))}
    case A.cypher_float{n}:
      Some{n}
    case _:
      None{}

def value_as_string(+v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_string{s}:
      Some{s}
    case _:
      None{}

def map_get_string(+entries: List<&2, A.CypherMapEntry>, +key: String) -> Maybe<&2, String>:
  match entries:
    case Nil{}:
      None{}
    case A.cypher_map_entry{k, v} <> rest:
      Bool.pick(
        Maybe<&2, String>,
        String.eq(k, key),
        value_as_string(v),
        map_get_string(rest, key)
      )

def or_f32(+opt: Maybe<&2, FL.F64>, +fallback: FL.F64) -> FL.F64:
  match opt:
    case None{}: fallback
    case Some{v}: v

def map_get_f32(+entries: List<&2, A.CypherMapEntry>, +key: String) -> Maybe<&2, FL.F64>:
  match entries:
    case Nil{}:
      None{}
    case A.cypher_map_entry{k, v} <> rest:
      Bool.pick(
        Maybe<&2, FL.F64>,
        String.eq(k, key),
        value_as_f32(v),
        map_get_f32(rest, key)
      )

def value_as_date_parts(+v: A.CypherValue) -> Maybe<&2, DateParts>:
  match v:
    case A.cypher_date{text}:
      parse_date_string(text)
    case A.cypher_local_datetime{text}:
      parse_date_string(text)
    case A.cypher_datetime{text}:
      parse_date_string(text)
    case _:
      None{}

def map_get_u32(+entries: List<&2, A.CypherMapEntry>, +key: String) -> Maybe<&2, U32>:
  match entries:
    case Nil{}:
      None{}
    case A.cypher_map_entry{k, v} <> rest:
      Bool.pick(
        Maybe<&2, U32>,
        String.eq(k, key),
        value_as_u32(v),
        map_get_u32(rest, key)
      )

def map_has_key(+entries: List<&2, A.CypherMapEntry>, +key: String) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case A.cypher_map_entry{k, _} <> rest:
      Bool.pick(Bool, String.eq(k, key), True{}, map_has_key(rest, key))

def map_get_date_parts(+entries: List<&2, A.CypherMapEntry>, +key: String) -> Maybe<&2, DateParts>:
  match entries:
    case Nil{}:
      None{}
    case A.cypher_map_entry{k, v} <> rest:
      Bool.pick(
        Maybe<&2, DateParts>,
        String.eq(k, key),
        value_as_date_parts(v),
        map_get_date_parts(rest, key)
      )

def date_from_quarter_mode(+y: U32, +q_opt: Maybe<&2, U32>, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  match q_opt:
    case Some{q}:
      date_from_quarter_doq(y, q, map_get_u32(entries, "dayOfQuarter"))
    case None{}:
      date_from_year_month(y, map_get_u32(entries, "month"), map_get_u32(entries, "day"))

def date_from_ordinal_mode(+y: U32, +ord_opt: Maybe<&2, U32>, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  match ord_opt:
    case Some{od}:
      Some{date_from_ordinal(y, od)}
    case None{}:
      date_from_quarter_mode(y, map_get_u32(entries, "quarter"), entries)

def date_from_week_mode(+y: U32, +week_opt: Maybe<&2, U32>, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  match week_opt:
    case Some{w}:
      date_from_week_dow(y, w, map_get_u32(entries, "dayOfWeek"))
    case None{}:
      date_from_ordinal_mode(y, map_get_u32(entries, "ordinalDay"), entries)

def date_from_year_mode(+y: U32, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  date_from_week_mode(y, map_get_u32(entries, "week"), entries)

def date_from_year_opt(+y_opt: Maybe<&2, U32>, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  match y_opt:
    case None{}:
      None{}
    case Some{y}:
      date_from_year_mode(y, entries)

def or_u32(+opt: Maybe<&2, U32>, +fallback: U32) -> U32:
  match opt:
    case Some{v}: v
    case None{}: fallback

def some_or_u32(+opt: Maybe<&2, U32>, +fallback: U32) -> Maybe<&2, U32>:
  match opt:
    case Some{v}: Some{v}
    case None{}: Some{fallback}

def base_week_year_parts(+p: DateParts) -> U32:
  match p:
    case date_parts{wy, _, _}:
      wy

def base_week_year(+by: U32, +bm: U32, +bd: U32) -> U32:
  base_week_year_parts(iso_week_date_parts(by, bm, bd))


def date_from_base_week(+y: U32, +w: U32, +dow_opt: Maybe<&2, U32>, +base_dow: U32) -> Maybe<&2, String>:
  match dow_opt:
    case Some{dow}:
      Some{date_from_week(y, w, dow)}
    case None{}:
      Some{date_from_week(y, w, base_dow)}
def base_quarter(+m: U32) -> U32:
  U32.add(U32.div(U32.sub(m, 1), 3), 1)

def quarter_start_month(+q: U32) -> U32:
  U32.add(U32.mul(U32.sub(q, 1), 3), 1)

def base_day_of_quarter(+y: U32, +m: U32, +d: U32) -> U32:
  +q = base_quarter(m)
  +qm = quarter_start_month(q)
  U32.add(U32.sub(U32.add(days_before_month(y, m), d), days_before_month(y, qm)), 0)

def date_from_base_quarter(+by: U32, +bm: U32, +bd: U32, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  +y = or_u32(map_get_u32(entries, "year"), by)
  +q = or_u32(map_get_u32(entries, "quarter"), base_quarter(bm))
  +doq = or_u32(map_get_u32(entries, "dayOfQuarter"), base_day_of_quarter(by, bm, bd))
  Some{date_from_quarter(y, q, doq)}

def date_from_base_parts(+base: DateParts, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  match base:
    case date_parts{by, bm, bd}:
      +has_week = map_has_key(entries, "week")
      +has_ord = map_has_key(entries, "ordinalDay")
      +has_q = map_has_key(entries, "quarter")
      Bool.pick(Maybe<&2, String>, Bool.or(has_week, Bool.or(has_ord, has_q)),
        Bool.pick(Maybe<&2, String>, has_week,
          date_from_base_week(or_u32(map_get_u32(entries, "year"), base_week_year(by, bm, bd)),
            or_u32(map_get_u32(entries, "week"), 1),
            map_get_u32(entries, "dayOfWeek"),
            iso_dow_from_civil(by, bm, bd)),
          Bool.pick(Maybe<&2, String>, has_ord,
            date_from_year_mode(or_u32(map_get_u32(entries, "year"), by), entries),
            date_from_base_quarter(by, bm, bd, entries))),
        date_from_year_month(or_u32(map_get_u32(entries, "year"), by),
          some_or_u32(map_get_u32(entries, "month"), bm),
          some_or_u32(map_get_u32(entries, "day"), bd)))

def date_from_base_opt(+base_opt: Maybe<&2, DateParts>, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  match base_opt:
    case Some{base}:
      date_from_base_parts(base, entries)
    case None{}:
      date_from_year_opt(map_get_u32(entries, "year"), entries)

def date_from_map_entries(+entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  date_from_base_opt(map_get_date_parts(entries, "date"), entries)




# --- Time map construction ---------------------------------------------------

def nanos_component(+opt: Maybe<&2, U32>, +mult: U32) -> U32:
  match opt:
    case Some{v}: U32.mul(v, mult)
    case None{}: 0

def nanos_from_map(+entries: List<&2, A.CypherMapEntry>) -> U32:
  U32.add(
    U32.add(nanos_component(map_get_u32(entries, "millisecond"), 1000000),
            nanos_component(map_get_u32(entries, "microsecond"), 1000)),
    nanos_component(map_get_u32(entries, "nanosecond"), 1))

def time_from_map_entries(+entries: List<&2, A.CypherMapEntry>) -> String:
  +h = or_u32(map_get_u32(entries, "hour"), 0)
  +m = or_u32(map_get_u32(entries, "minute"), 0)
  +sec = or_u32(map_get_u32(entries, "second"), 0)
  +nanos = nanos_from_map(entries)
  format_time(h, m, sec, nanos)

def datetime_from_map_opt(+ds_opt: Maybe<&2, String>, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  match ds_opt:
    case None{}:
      None{}
    case Some{ds}:
      Some{String.append(ds, String.append("T", time_from_map_entries(entries)))}


# --- String normalization ----------------------------------------------------

type StrPair is Data:
  sp{fst: String, snd: String}


def split_at_str_join(+char: Char, parts: Pair(String, String)) -> Pair(String, String):
  match parts:
    case (left, right):
      (SCon{char, left}, right)

def split_at_str(+value: String, +count: U32) -> Pair(String, String):
  match value:
    case SNil{}:
      ("", "")
    case SCon{char, rest}:
      match count:
        case 0:
          (SNil{}, SCon{char, rest})
        case _:
          +pred = U32.sub(count, 1)
          split_at_str_join(char, split_at_str(rest, pred))



def is_digit_str(+text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{c, tail}:
      Bool.pick(Bool, is_digit_char(c), is_digit_str(tail), False{})

# -- YYYY-MM --
def normalize_date_ym_parts(+text: String, parts: Pair(String, String)) -> String:
  match parts:
    case (y, rest):
      match rest:
        case SCon{'-', +mm}:
          Bool.pick(String, is_digit_str(mm),
            String.append(y, String.append("-", String.append(mm, "-01"))),
            text)
        case _:
          text

# -- YYYY-MM-DD compact 8 (YYYYMMDD) --
def normalize_date_ym(+text: String) -> String:
  normalize_date_ym_parts(text, split_at_str(text, 4))

def normalize_date_mmdd_parts(+y: String, parts: Pair(String, String)) -> String:
  match parts:
    case (+m, +d):
      String.append(y, String.append("-", String.append(m, String.append("-", d))))

# -- YYYYDDD / YYYYWww compact 7 --
def normalize_date_mmdd(+y: String, +rest: String) -> String:
  normalize_date_mmdd_parts(y, split_at_str(rest, 2))

def normalize_date_ordinal_od(+y: String, +ord_s: String, +yv: U32, +od_opt: Maybe<&2, U32>) -> String:
  match od_opt:
    case None{}: String.append(y, String.append("-", ord_s))
    case Some{od}:
      date_from_ordinal(yv, od)

def normalize_date_ordinal_y(+y: String, +ord_s: String, +yv_opt: Maybe<&2, U32>) -> String:
  match yv_opt:
    case None{}: String.append(y, String.append("-", ord_s))
    case Some{yv}:
      normalize_date_ordinal_od(y, ord_s, yv, parse_u32_text(ord_s))

def normalize_date_ordinal(+y: String, +ord_s: String) -> String:
  normalize_date_ordinal_y(y, ord_s, parse_u32_text(y))

def normalize_date_ordinal_dashed_parts(+text: String, parts: Pair(String, String)) -> String:
  match parts:
    case (y, rest):
      match rest:
        case SCon{'-', +ord_s}:
          Bool.pick(String, is_digit_str(ord_s),
            normalize_date_ordinal(y, ord_s),
            text)
        case _:
          text

# -- week dates --
def normalize_date_ordinal_dashed(+text: String) -> String:
  normalize_date_ordinal_dashed_parts(text, split_at_str(text, 4))

def normalize_week_tail_ds(+yv: U32, +w: U32, +ds: String, +d_opt: Maybe<&2, U32>) -> String:
  match d_opt:
    case None{}: date_from_week(yv, w, 1)
    case Some{d}: date_from_week(yv, w, d)

def normalize_week_tail_ws(+yv: U32, +ws: String, +ds: String, +w_opt: Maybe<&2, U32>) -> String:
  match w_opt:
    case None{}: format_date(yv, 1, 1)
    case Some{w}:
      normalize_week_tail_ds(yv, w, ds, parse_u32_text(ds))

def normalize_week_tail2_w(+yv: U32, +tail: String, +w_opt: Maybe<&2, U32>) -> String:
  match w_opt:
    case None{}: format_date(yv, 1, 1)
    case Some{w}: date_from_week(yv, w, 1)

def normalize_week_tail2(+yv: U32, +tail: String) -> String:
  normalize_week_tail2_w(yv, tail, parse_u32_text(tail))

def normalize_week_tail_str_parts(+yv: U32, +tail: String, +parts: List<&2, String>) -> String:
  match parts:
    case Nil{}:
      format_date(yv, 1, 1)
    case +ws <> rest:
      match rest:
        case Nil{}:
          normalize_week_tail2(yv, ws)
        case ds <> _:
          normalize_week_tail_ws(yv, ws, ds, parse_u32_text(ws))

def normalize_week_tail_str_y(+y: String, +tail: String, +yv_opt: Maybe<&2, U32>) -> String:
  match yv_opt:
    case None{}: String.append(y, String.append("-W", tail))
    case Some{yv}:
      normalize_week_tail_str_parts(yv, tail, String.split(tail, '-'))

def normalize_week_tail_str(+y: String, +tail: String) -> String:
  normalize_week_tail_str_y(y, tail, parse_u32_text(y))

def normalize_date_week_dashed_parts(+text: String, parts: Pair(String, String)) -> String:
  match parts:
    case (+y, rest):
      match rest:
        case SCon{'-', SCon{'W', tail}}:
          normalize_week_tail_str(y, tail)
        case SCon{'W', tail}:
          normalize_week_tail_str(y, tail)
        case _:
          text

def normalize_date_week_dashed(+text: String) -> String:
  normalize_date_week_dashed_parts(text, split_at_str(text, 4))

def normalize_week_tail3_parts(+yv: U32, parts: Pair(String, String)) -> String:
  match parts:
    case (+ws, ds):
      normalize_week_tail_ws(yv, ws, ds, parse_u32_text(ws))

def normalize_week_tail3(+yv: U32, +tail: String) -> String:
  normalize_week_tail3_parts(yv, split_at_str(tail, 2))

def normalize_week_tail(+yv: U32, +tail: String) -> String:
  +len = String.length(tail)
  Bool.pick(String, Nat.is_eq(len, 2n),
    normalize_week_tail2(yv, tail),
    Bool.pick(String, Nat.is_eq(len, 3n),
      normalize_week_tail3(yv, tail),
      format_date(yv, 1, 1)))

def normalize_date_week_y(+text: String, +y: String, +tail: String, +yv_opt: Maybe<&2, U32>) -> String:
  match yv_opt:
    case None{}: text
    case Some{yv}:
      normalize_week_tail(yv, tail)

def normalize_date_week_compact_parts(+text: String, parts: Pair(String, String)) -> String:
  match parts:
    case (+y, rest):
      match rest:
        case SCon{'W', tail}:
          normalize_date_week_y(text, y, tail, parse_u32_text(y))
        case _:
          text

def normalize_date_week_compact(+text: String) -> String:
  normalize_date_week_compact_parts(text, split_at_str(text, 4))

def normalize_date_compact8_parts(+text: String, parts: Pair(String, String)) -> String:
  match parts:
    case (y, +rest):
      match rest:
        case SCon{'W', _}:
          normalize_date_week_compact(text)
        case SCon{'-', _}:
          text
        case _:
          Bool.pick(String, is_digit_str(rest),
            normalize_date_mmdd(y, rest),
            text)

def normalize_date_compact8(+text: String) -> String:
  normalize_date_compact8_parts(text, split_at_str(text, 4))

def normalize_date_compact7_parts(+text: String, parts: Pair(String, String)) -> String:
  match parts:
    case (y, +rest):
      match rest:
        case SCon{'W', _}:
          normalize_date_week_compact(text)
        case SCon{'-', _}:
          text
        case _:
          Bool.pick(String, is_digit_str(rest), normalize_date_ordinal(y, rest), text)

# -- YYYYMM / YYYYWw compact 6 --
def normalize_date_compact7(+text: String) -> String:
  normalize_date_compact7_parts(text, split_at_str(text, 4))

def normalize_date_compact6_parts(+text: String, parts: Pair(String, String)) -> String:
  match parts:
    case (y, +rest):
      match rest:
        case SCon{'W', _}:
          normalize_date_week_compact(text)
        case SCon{'-', _}:
          text
        case _:
          Bool.pick(String, is_digit_str(rest),
            String.append(y, String.append("-", String.append(rest, "-01"))),
            text)

# -- ordinal YYYYDDD / YYYY-DDD --
def normalize_date_compact6(+text: String) -> String:
  normalize_date_compact6_parts(text, split_at_str(text, 4))

def normalize_date_len10(+text: String) -> String:
  +has_w = String.contains(text, "W")
  Bool.pick(String, has_w,
    normalize_date_week_dashed(text),
    text)

def normalize_date_dashed8(+text: String) -> String:
  +has_w = String.contains(text, "W")
  Bool.pick(String, has_w,
    normalize_date_week_dashed(text),
    normalize_date_ordinal_dashed(text))

def normalize_date_len8(+text: String) -> String:
  +has_dash = String.contains(text, "-")
  Bool.pick(String, has_dash,
    normalize_date_dashed8(text),
    normalize_date_compact8(text))

def normalize_date_len7(+text: String) -> String:
  +has_dash = String.contains(text, "-")
  Bool.pick(String, has_dash,
    normalize_date_ym(text),
    normalize_date_compact7(text))

def normalize_date_string(+text: String) -> String:
  +len = String.length(text)
  Bool.pick(String, Nat.is_eq(len, 10n),
    normalize_date_len10(text),
    Bool.pick(String, Nat.is_eq(len, 8n),
      normalize_date_len8(text),
      Bool.pick(String, Nat.is_eq(len, 7n),
        normalize_date_len7(text),
        Bool.pick(String, Nat.is_eq(len, 6n),
          normalize_date_compact6(text),
          Bool.pick(String, Nat.is_eq(len, 4n),
            Bool.pick(String, is_digit_str(text), String.append(text, "-01-01"), text),
            text)))))

def is_tz_start(+c: Char) -> Bool:
  Bool.or(U32.is_eq(Char.to_u32(c), Char.to_u32('Z')),
  Bool.or(U32.is_eq(Char.to_u32(c), Char.to_u32('+')),
  Bool.or(U32.is_eq(Char.to_u32(c), Char.to_u32('-')),
         U32.is_eq(Char.to_u32(c), Char.to_u32('[')))))

def split_time_tz_go(+text: String, +acc: String, +seen_digit: Bool) -> Pair(String, String):
  match text:
    case SNil{}:
      (acc, "")
    case SCon{+c, +tail}:
      Bool.pick(Pair(String, String),
        Bool.and(seen_digit, is_tz_start(c)),
        (acc, SCon{c, tail}),
        split_time_tz_go(tail, String.append(acc, String.from_list([c])), Bool.or(seen_digit, is_digit_char(c))))

def split_time_tz(+text: String) -> Pair(String, String):
  # find timezone start: Z, +HH, -HH, [name] - but be careful not to split sign in middle wrongly
  # scan for Z, +, -, [ after first char of time
  split_time_tz_go(text, "", False{})

def strip_time_tz_pair(p: Pair(String, String)) -> String:
  match p:
    case (time_part, _):
      time_part

def strip_time_tz(+text: String) -> String:
  strip_time_tz_pair(split_time_tz(text))

def normalize_time_hhmmss_p2(+hh: String, parts: Pair(String, String)) -> String:
  match parts:
    case (mm, ss):
      String.append(hh, String.append(":", String.append(mm, String.append(":", ss))))

def normalize_time_hhmmss_p1(parts: Pair(String, String)) -> String:
  match parts:
    case (hh, rest):
      normalize_time_hhmmss_p2(hh, split_at_str(rest, 2))

def normalize_time_hhmmss(+text: String) -> String:
  # HHMMSS -> HH:MM:SS
  normalize_time_hhmmss_p1(split_at_str(text, 2))

def normalize_time_hhmm_p1(parts: Pair(String, String)) -> String:
  match parts:
    case (hh, mm):
      String.append(hh, String.append(":", mm))

def normalize_time_hhmm(+text: String) -> String:
  # HHMM -> HH:MM:00
  normalize_time_hhmm_p1(split_at_str(text, 2))

def normalize_time_hms(+text: String) -> String:
  +len = String.length(text)
  Bool.pick(String, Nat.is_eq(len, 8n),
    text,
    Bool.pick(String, Nat.is_eq(len, 6n),
      normalize_time_hhmmss(text),
      Bool.pick(String, Nat.is_eq(len, 4n),
        normalize_time_hhmm(text),
        Bool.pick(String, Nat.is_eq(len, 2n),
          String.append(text, ":00"),
          text))))

def normalize_time_frac(+frac_parts: Maybe<&2, StrPair>, +orig: String) -> String:
  match frac_parts:
    case None{}:
      normalize_time_hms(orig)
    case Some{p}:
      match p:
        case sp{hms, frac}:
          String.append(normalize_time_hms(hms), String.append(".", frac))

def split_once_char_go(+text: String, +sep: Char, +acc: String) -> Maybe<&2, StrPair>:
  match text:
    case SNil{}:
      None{}
    case SCon{+c, +tail}:
      Bool.pick(Maybe<&2, StrPair>, U32.is_eq(Char.to_u32(c), Char.to_u32(sep)),
        Some{sp{acc, tail}},
        split_once_char_go(tail, sep, String.append(acc, String.from_list([c]))))
def split_once_char(+text: String, +sep: Char) -> Maybe<&2, StrPair>:
  split_once_char_go(text, sep, "")

def normalize_time_core(+text: String) -> String:
  normalize_time_frac(split_once_char(text, '.'), text)

def normalize_tz_hh(+tz: String) -> String:
  String.append(tz, ":00")

def normalize_tz_hhmm_p(+sign: String, parts: Pair(String, String)) -> String:
  match parts:
    case (hh, mm):
      String.append(sign, String.append(hh, String.append(":", mm)))

def normalize_tz_hhmm_parts(+sign: String, +rest: String) -> String:
  normalize_tz_hhmm_p(sign, split_at_str(rest, 2))

def normalize_tz_hhmm(+tz: String) -> String:
  normalize_tz_hhmm_parts(String.take(tz, 1n), String.drop(tz, 1n))

def is_zero_offset(+tz: String) -> Bool:
  Bool.or(String.eq(tz, "+00:00"),
  Bool.or(String.eq(tz, "-00:00"),
  Bool.or(String.eq(tz, "+0000"),
  Bool.or(String.eq(tz, "-0000"),
  Bool.or(String.eq(tz, "+00"),
         String.eq(tz, "-00"))))))

def normalize_tz_hhmmss(+tz: String) -> String:
  +sign = String.take(tz, 1n)
  +rest = String.drop(tz, 1n)
  +hh = String.take(rest, 2n)
  +mm = String.take(String.drop(rest, 3n), 2n)
  +ss = String.take(String.drop(rest, 6n), 2n)
  Bool.pick(String, String.eq(ss, "00"),
    String.append(sign, String.append(hh, String.append(":", mm))),
    tz)

def normalize_tz_offset(+tz: String) -> String:
  +len = String.length(tz)
  Bool.pick(String, Nat.is_eq(len, 0n),
    tz,
    Bool.pick(String, String.eq(tz, "Z"),
      tz,
      Bool.pick(String, is_zero_offset(tz),
        "Z",
        Bool.pick(String, Nat.is_eq(len, 3n),
          normalize_tz_hh(tz),
          Bool.pick(String, Nat.is_eq(len, 5n),
            normalize_tz_hhmm(tz),
            Bool.pick(String, Nat.is_eq(len, 9n),
              normalize_tz_hhmmss(tz),
              tz))))))

def normalize_tz_named_parts(+tz: String, parts: Maybe<&2, StrPair>) -> String:
  match parts:
    case None{}:
      tz
    case Some{p}:
      match p:
        case sp{offset, name_rest}:
          String.append(normalize_tz_offset(offset), String.append("[", name_rest))

def normalize_tz_named(+tz: String) -> String:
  normalize_tz_named_parts(tz, split_once_char(tz, '['))

def normalize_tz(+tz: String) -> String:
  +len = String.length(tz)
  Bool.pick(String, Nat.is_eq(len, 0n),
    tz,
    Bool.pick(String, String.eq(tz, "Z"),
      tz,
      Bool.pick(String, String.contains(tz, "["),
        normalize_tz_named(tz),
        normalize_tz_offset(tz))))

def tz_suffix_from_map_opt(+opt: Maybe<&2, String>) -> String:
  match opt:
    case None{}: "Z"
    case Some{tz}: normalize_tz(tz)

def tz_suffix_from_map(+entries: List<&2, A.CypherMapEntry>) -> String:
  tz_suffix_from_map_opt(map_get_string(entries, "timezone"))

def normalize_time_tz_pair(p: Pair(String, String)) -> String:
  match p:
    case (time_part, tz_part):
      String.append(normalize_time_core(time_part), normalize_tz(tz_part))

def normalize_time_split_tz(+text: String) -> String:
  normalize_time_tz_pair(split_time_tz(text))

def normalize_time_string(+text: String) -> String:
  normalize_time_split_tz(text)

def normalize_datetime_pair(p: StrPair) -> String:
  match p:
    case sp{date_part, time_part}:
      String.append(normalize_date_string(date_part), String.append("T", normalize_time_string(time_part)))

def normalize_datetime_split(+text: String, parts: Maybe<&2, StrPair>) -> String:
  match parts:
    case None{}:
      # maybe just a date
      normalize_date_string(text)
    case Some{p}:
      normalize_datetime_pair(p)

def normalize_datetime_string(+text: String) -> String:
  normalize_datetime_split(text, split_once_char(text, 'T'))

def normalize_localdatetime_string(+text: String) -> String:
  normalize_datetime_string(text)

def datetime_from_map_entries(+entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  datetime_from_map_opt(date_from_map_entries(entries), entries)
# --- Temporal property access ------------------------------------------------


def date_day_of_quarter(+y: U32, +m: U32, +d: U32) -> Maybe<&2, A.CypherValue>:
  +q = U32.add(U32.div(U32.sub(m, 1), 3), 1)
  +qstart = U32.add(U32.mul(U32.sub(q, 1), 3), 1)
  +doy = U32.add(days_before_month(y, m), d)
  +qstart_doy = U32.add(days_before_month(y, qstart), 1)
  Some{A.cypher_integer{U32.add(U32.sub(doy, qstart_doy), 1)}}

def date_week_year_prop_parts(+p: DateParts) -> Maybe<&2, A.CypherValue>:
  match p:
    case date_parts{wy, _, _}:
      Some{A.cypher_integer{wy}}

def date_week_prop_parts(+p: DateParts) -> Maybe<&2, A.CypherValue>:
  match p:
    case date_parts{_, w, _}:
      Some{A.cypher_integer{w}}

def date_week_year_prop(+y: U32, +m: U32, +d: U32) -> Maybe<&2, A.CypherValue>:
  date_week_year_prop_parts(iso_week_date_parts(y, m, d))

def date_week_prop(+y: U32, +m: U32, +d: U32) -> Maybe<&2, A.CypherValue>:
  date_week_prop_parts(iso_week_date_parts(y, m, d))

def date_dow_prop(+y: U32, +m: U32, +d: U32) -> Maybe<&2, A.CypherValue>:
  Some{A.cypher_integer{iso_dow_from_civil(y, m, d)}}

def date_property_parts(+y: U32, +m: U32, +d: U32, +key: String) -> Maybe<&2, A.CypherValue>:
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "year"), Some{A.cypher_integer{y}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "month"), Some{A.cypher_integer{m}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "day"), Some{A.cypher_integer{d}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "ordinalDay"), Some{A.cypher_integer{U32.add(days_before_month(y, m), d)}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "weekYear"), date_week_year_prop(y, m, d),
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "week"), date_week_prop(y, m, d),
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "dayOfWeek"), date_dow_prop(y, m, d),
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "weekDay"), date_dow_prop(y, m, d),
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "quarter"), Some{A.cypher_integer{U32.add(U32.div(U32.sub(m, 1), 3), 1)}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "dayOfQuarter"), date_day_of_quarter(y, m, d),
  None{}))))))))))

def date_property_from_parsed(+parsed: Maybe<&2, DateParts>, +key: String) -> Maybe<&2, A.CypherValue>:
  match parsed:
    case None{}:
      None{}
    case Some{result}:
      match result:
        case date_parts{y, m, d}:
          date_property_parts(y, m, d, key)

def date_property(+text: String, +key: String) -> Maybe<&2, A.CypherValue>:
  date_property_from_parsed(parse_date_string(text), key)
def split_temporal_time_go(+text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{'T', tail}:
      tail
    case SCon{'t', tail}:
      tail
    case SCon{' ', tail}:
      tail
    case SCon{_, tail}:
      split_temporal_time_go(tail)

def split_temporal_time(+text: String) -> String:
  split_temporal_time_go(text)

def time_property_parts(+tp: TimeParts, +key: String) -> Maybe<&2, A.CypherValue>:
  match tp:
    case time_parts{h, m, sec, nanos}:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "hour"), Some{A.cypher_integer{h}},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "minute"), Some{A.cypher_integer{m}},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "second"), Some{A.cypher_integer{sec}},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "millisecond"), Some{A.cypher_integer{U32.div(nanos, 1000000)}},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "microsecond"), Some{A.cypher_integer{U32.div(nanos, 1000)}},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "nanosecond"), Some{A.cypher_integer{nanos}},
      None{}))))))

def time_property_from_parsed(+parsed: Maybe<&2, TimeParts>, +key: String) -> Maybe<&2, A.CypherValue>:
  match parsed:
    case None{}:
      None{}
    case Some{tp}:
      time_property_parts(tp, key)

# --- Timezone properties -----------------------------------------------------

def tz_is_negative(+tz: String) -> Bool:
  String.starts_with(tz, "-")

def tz_offset_digits(+tz: String) -> String:
  Bool.pick(String, String.starts_with(tz, "+"), String.drop(tz, 1n),
  Bool.pick(String, String.starts_with(tz, "-"), String.drop(tz, 1n),
    tz))

def u32_from_dec_digit(+c: Char) -> U32:
  U32.sub(Char.to_u32(c), 48)

def u32_from_dec_go(+text: String, +acc: U32) -> U32:
  match text:
    case SNil{}:
      acc
    case SCon{c, rest}:
      Bool.pick(U32, is_digit_char(c),
        u32_from_dec_go(rest, U32.add(U32.mul(acc, 10), u32_from_dec_digit(c))),
        acc)

def u32_from_dec(+text: String) -> U32:
  u32_from_dec_go(text, 0)

def tz_parse_hhmm(+s: String) -> Pair(U32, U32):
  +len = String.length(s)
  Bool.pick(Pair(U32, U32), Nat.is_eq(len, 2n),
    (u32_from_dec(s), 0),
  Bool.pick(Pair(U32, U32), Nat.is_eq(len, 4n),
    (u32_from_dec(String.take(s, 2n)), u32_from_dec(String.drop(s, 2n))),
  Bool.pick(Pair(U32, U32), Nat.is_eq(len, 5n),
    (u32_from_dec(String.take(s, 2n)), u32_from_dec(String.drop(s, 3n))),
  Bool.pick(Pair(U32, U32), Nat.is_eq(len, 6n),
    (u32_from_dec(String.take(s, 2n)), u32_from_dec(String.drop(s, 4n))),
    (0, 0)))))

def tz_parse_hhmmss(+s: String) -> Pair(U32, Pair(U32, U32)):
  +len = String.length(s)
  Bool.pick(Pair(U32, Pair(U32, U32)), Nat.is_eq(len, 9n),
    (u32_from_dec(String.take(s, 2n)), (u32_from_dec(String.take(String.drop(s, 3n), 2n)), u32_from_dec(String.take(String.drop(s, 6n), 2n)))),
    (0, (0, 0)))

type TzOffset is Data:
  tz_off{neg: Bool, secs: U32}

def tz_off_zero() -> TzOffset:
  tz_off{False{}, 0}

def tz_bracket_pos_go(+tz: String, +n: Nat) -> Nat:
  match tz:
    case SNil{}: n
    case SCon{'[', _}: n
    case SCon{_, rest}: tz_bracket_pos_go(rest, (1n + n : Nat))

def tz_bracket_pos(+tz: String) -> Nat:
  tz_bracket_pos_go(tz, 0n)

def tz_bracket_name_inner(+text: String, +acc: String) -> String:
  match text:
    case SNil{}: acc
    case SCon{']', _}: acc
    case SCon{c, rest}: tz_bracket_name_inner(rest, String.append(acc, String.from_list([c])))

def tz_bracket_name_go(+text: String, +acc: String) -> String:
  match text:
    case SNil{}: acc
    case SCon{'[', rest}: tz_bracket_name_inner(rest, "")
    case SCon{_, rest}: tz_bracket_name_go(rest, acc)

def tz_bracket_name(+tz: String) -> String:
  tz_bracket_name_go(String.drop(tz, tz_bracket_pos(tz)), "")

def tz_offset_string(+tz: String) -> String:
  Bool.pick(String, String.eq(tz, ""), "Z",
  Bool.pick(String, String.eq(tz, "Z"), "Z",
  Bool.pick(String, String.contains(tz, "["),
    normalize_tz_offset(String.take(tz, tz_bracket_pos(tz))),
    normalize_tz_offset(tz))))

def tz_name_or_offset(+tz: String) -> String:
  Bool.pick(String, String.contains(tz, "["),
    tz_bracket_name(tz),
    Bool.pick(String, String.eq(tz, ""), "Z", tz_offset_string(tz)))

def tz_off_hhmm_pair(+neg: Bool, p: Pair(U32, U32)) -> TzOffset:
  match p:
    case (hh, mm):
      tz_off{neg, U32.add(U32.mul(hh, 3600), U32.mul(mm, 60))}

def tz_off_hhmm(+neg: Bool, +digits: String) -> TzOffset:
  tz_off_hhmm_pair(neg, tz_parse_hhmm(digits))

def tz_off_hhmmss_pair(+neg: Bool, p: Pair(U32, Pair(U32, U32))) -> TzOffset:
  match p:
    case (hh, rest):
      match rest:
        case (mm, ss):
          tz_off{neg, U32.add(U32.add(U32.mul(hh, 3600), U32.mul(mm, 60)), ss)}

def tz_off_hhmmss(+neg: Bool, +digits: String) -> TzOffset:
  tz_off_hhmmss_pair(neg, tz_parse_hhmmss(digits))

def tz_off_numeric(+tz: String) -> TzOffset:
  +neg = tz_is_negative(tz)
  +digits = tz_offset_digits(tz)
  +len = String.length(digits)
  Bool.pick(TzOffset, Nat.is_eq(len, 8n),
    tz_off_hhmmss(neg, digits),
    tz_off_hhmm(neg, digits))

def tz_off_secs(+tz: String) -> TzOffset:
  Bool.pick(TzOffset, String.eq(tz, "Z"),
    tz_off_zero(),
  Bool.pick(TzOffset, String.eq(tz, "UTC"),
    tz_off_zero(),
  Bool.pick(TzOffset, String.contains(tz, "["),
    tz_off_numeric(normalize_tz_offset(String.take(tz, tz_bracket_pos(tz)))),
    tz_off_numeric(tz))))

def tz_off_to_cypher(+off: TzOffset, +div: U32) -> A.CypherValue:
  match off:
    case tz_off{neg, secs}:
      +v = U32.div(secs, div)
      Bool.pick(A.CypherValue, Bool.and(neg, Bool.not(U32.is_eq(v, 0))),
        A.cypher_negative_integer{v},
        A.cypher_integer{v})

def time_tz_property_pair(p: Pair(String, String), +key: String) -> Maybe<&2, A.CypherValue>:
  match p:
    case (_, +tz):
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(tz, ""),
        None{},
        Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "timezone"),
          Some{A.cypher_string{tz_name_or_offset(tz)}},
        Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "offset"),
          Some{A.cypher_string{tz_offset_string(tz)}},
        Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "offsetMinutes"),
          Some{tz_off_to_cypher(tz_off_secs(tz), 60)},
        Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "offsetSeconds"),
          Some{tz_off_to_cypher(tz_off_secs(tz), 1)},
          None{})))))

def time_tz_property(+text: String, +key: String) -> Maybe<&2, A.CypherValue>:
  time_tz_property_pair(split_time_tz(text), key)

def nat_lt(+a: Nat, +b: Nat) -> Bool:
  match a:
    case 0n:
      match b:
        case 0n:
          False{}
        case 1n+_:
          True{}
    case 1n+ap:
      match b:
        case 0n:
          False{}
        case 1n+bp:
          nat_lt(ap, bp)

def u32_lt(+a: U32, +b: U32) -> Bool:
  nat_lt(U32.to_nat(a), U32.to_nat(b))

def u32_gt(+a: U32, +b: U32) -> Bool:
  nat_lt(U32.to_nat(b), U32.to_nat(a))

def date_next_day_parts(+y: U32, +m: U32, +d: U32) -> DateParts:
  +dim = days_in_month(y, m)
  Bool.pick(DateParts, u32_lt(d, dim),
    date_parts{y, m, U32.add(d, 1)},
    Bool.pick(DateParts, u32_lt(m, 12),
      date_parts{y, U32.add(m, 1), 1},
      date_parts{U32.add(y, 1), 1, 1}))

def date_prev_day_prev_month(+y: U32, +pm: U32) -> DateParts:
  date_parts{y, pm, days_in_month(y, pm)}

def date_prev_day_parts(+y: U32, +m: U32, +d: U32) -> DateParts:
  Bool.pick(DateParts, u32_gt(d, 1),
    date_parts{y, m, U32.sub(d, 1)},
    Bool.pick(DateParts, u32_gt(m, 1),
      date_prev_day_prev_month(y, U32.sub(m, 1)),
      date_parts{U32.sub(y, 1), 12, 31}))

# --- Temporal comparison keys -------------------------------------------------

def nat_sub(+a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n:
      0n
    case 1n+ap:
      match b:
        case 0n:
          1n+ap
        case 1n+bp:
          nat_sub(ap, bp)

def pad_zeros(+n: Nat, +s: String) -> String:
  match n:
    case 0n:
      s
    case 1n+p:
      pad_zeros(p, String.append("0", s))

def pad_str_left(+s: String, +width: U32) -> String:
  Bool.pick(String, Bool.not(u32_lt(U32.from_nat(String.length(s)), width)),
    s,
    pad_zeros(nat_sub(U32.to_nat(width), String.length(s)), s))

def pad_u32_left(+value: U32, +width: U32) -> String:
  pad_str_left(U32.show(value), width)

def time_total_secs(+h: U32, +m: U32, +sec: U32) -> U32:
  U32.add(U32.mul(h, 3600), U32.add(U32.mul(m, 60), sec))

def time_utc_key_canon(+secs: U32, +nanos: U32) -> String:
  # normalize secs into 0..86399
  +s = U32.mod(secs, 86400)
  String.append(pad_u32_left(s, 5), String.append(".", pad_u32_left(nanos, 9)))

def time_utc_key_from_secs(+local_secs: U32, +nanos: U32, +off: TzOffset) -> String:
  match off:
    case tz_off{neg, off_secs}:
      Bool.pick(String, neg,
        # offset negative means UTC = local - (-off) = local + off
        time_utc_key_canon(U32.add(local_secs, off_secs), nanos),
        # offset positive means UTC = local - off
        Bool.pick(String, Bool.not(u32_lt(local_secs, off_secs)),
          time_utc_key_canon(U32.sub(local_secs, off_secs), nanos),
          # wrapped before midnight: add day
          time_utc_key_canon(U32.sub(U32.add(local_secs, 86400), off_secs), nanos)))

def time_utc_key_parts(+tp: TimeParts, +tz: String) -> String:
  match tp:
    case time_parts{h, m, sec, nanos}:
      time_utc_key_from_secs(time_total_secs(h, m, sec), nanos, tz_off_secs(tz))

def time_utc_key_tz(+tp: TimeParts, p: Pair(String, String)) -> String:
  match p:
    case (_, +tz):
      time_utc_key_parts(tp, Bool.pick(String, String.eq(tz, ""), "Z", tz))

def time_utc_key_parsed(+parsed: Maybe<&2, TimeParts>, +text: String) -> String:
  match parsed:
    case None{}:
      text
    case Some{tp}:
      time_utc_key_tz(tp, split_time_tz(text))

def time_utc_key(+text: String) -> String:
  time_utc_key_parsed(parse_time_string(text), text)

def datetime_utc_key_fmt(+y: U32, +m: U32, +d: U32, +secs: U32, +nanos: U32) -> String:
  String.append(format_date(y, m, d), String.append("T", time_utc_key_canon(secs, nanos)))

def datetime_utc_key_fmt_nd(+p: DateParts, +secs: U32, +nanos: U32) -> String:
  match p:
    case date_parts{y, m, d}:
      datetime_utc_key_fmt(y, m, d, secs, nanos)

def datetime_utc_key_fmt_pd(+p: DateParts, +secs: U32, +nanos: U32) -> String:
  match p:
    case date_parts{y, m, d}:
      datetime_utc_key_fmt(y, m, d, secs, nanos)

def datetime_utc_key_fmt_next_day(+y: U32, +m: U32, +d: U32, +secs: U32, +nanos: U32) -> String:
  datetime_utc_key_fmt_nd(date_next_day_parts(y, m, d), secs, nanos)

def datetime_utc_key_fmt_prev_day(+y: U32, +m: U32, +d: U32, +secs: U32, +nanos: U32) -> String:
  datetime_utc_key_fmt_pd(date_prev_day_parts(y, m, d), secs, nanos)

def datetime_utc_key_add_secs(+y: U32, +m: U32, +d: U32, +local_secs: U32, +nanos: U32, +off_secs: U32) -> String:
  +total = U32.add(local_secs, off_secs)
  Bool.pick(String, u32_lt(total, 86400),
    datetime_utc_key_fmt(y, m, d, total, nanos),
    datetime_utc_key_fmt_next_day(y, m, d, U32.sub(total, 86400), nanos))

def datetime_utc_key_sub_secs(+y: U32, +m: U32, +d: U32, +local_secs: U32, +nanos: U32, +off_secs: U32) -> String:
  Bool.pick(String, Bool.not(u32_lt(local_secs, off_secs)),
    datetime_utc_key_fmt(y, m, d, U32.sub(local_secs, off_secs), nanos),
    datetime_utc_key_fmt_prev_day(y, m, d, U32.sub(U32.add(local_secs, 86400), off_secs), nanos))

def datetime_utc_key_apply_offset(+y: U32, +m: U32, +d: U32, +local_secs: U32, +nanos: U32, +off: TzOffset) -> String:
  match off:
    case tz_off{neg, off_secs}:
      Bool.pick(String, neg,
        datetime_utc_key_add_secs(y, m, d, local_secs, nanos, off_secs),
        datetime_utc_key_sub_secs(y, m, d, local_secs, nanos, off_secs))

def datetime_utc_key_adjusted_parsed(+dp: Maybe<&2, DateParts>, +tp: Maybe<&2, TimeParts>, +raw_date: String, +raw_core: String, +tz: String) -> String:
  match dp:
    case None{}:
      String.append(raw_date, String.append("T", raw_core))
    case Some{date_parts{y, m, d}}:
      match tp:
        case None{}:
          String.append(format_date(y,m,d), String.append("T", raw_core))
        case Some{time_parts{h, mi, sec, nanos}}:
          datetime_utc_key_apply_offset(y, m, d, time_total_secs(h, mi, sec), nanos, tz_off_secs(tz))

def datetime_utc_key_adjusted(+date_part: String, +core: String, +tz: String) -> String:
  datetime_utc_key_adjusted_parsed(parse_date_string(date_part), parse_time_string(core), date_part, core, tz)

def datetime_utc_key_with_tz_pair(+date_part: String, +time_part: String, p: Pair(String, String)) -> String:
  match p:
    case (core, +tz):
      Bool.pick(String, String.eq(tz, ""),
        String.append(normalize_date_string(date_part), String.append("T", time_part)),
        datetime_utc_key_adjusted(date_part, core, tz))

def datetime_utc_key_with_tz(+date_part: String, +time_part: String) -> String:
  datetime_utc_key_with_tz_pair(date_part, time_part, split_time_tz(time_part))

def datetime_utc_key_split(+parts: Maybe<&2, StrPair>) -> String:
  match parts:
    case None{}:
      ""
    case Some{p}:
      match p:
        case sp{date_part, time_part}:
          datetime_utc_key_with_tz(date_part, time_part)

def datetime_utc_key(+text: String) -> String:
  datetime_utc_key_split(split_once_char(text, 'T'))

def time_property(+text: String, +key: String) -> Maybe<&2, A.CypherValue>:
  Bool.pick(Maybe<&2, A.CypherValue>,
    Bool.or(String.eq(key, "timezone"), Bool.or(String.eq(key, "offset"), Bool.or(String.eq(key, "offsetMinutes"), String.eq(key, "offsetSeconds")))),
    time_tz_property(text, key),
    time_property_from_parsed(parse_time_string(text), key))

def datetime_time_property(+text: String, +key: String) -> Maybe<&2, A.CypherValue>:
  time_property(split_temporal_time(text), key)

def temporal_property_date_or_time(+date_opt: Maybe<&2, A.CypherValue>, +text: String, +key: String) -> Maybe<&2, A.CypherValue>:
  match date_opt:
    case Some{v}:
      Some{v}
    case None{}:
      datetime_time_property(text, key)

# --- Duration ----------------------------------------------------------------

type DurationParts is Data:
  dur_parts{neg: Bool, months: U32, days: U32, secs: U32, nanos: U32}

def dur_zero() -> DurationParts:
  dur_parts{False{}, 0, 0, 0, 0}

def dur_is_zero_parts(+mo: U32, +da: U32, +se: U32, +ns: U32) -> Bool:
  Bool.and(Bool.and(U32.is_eq(mo,0), U32.is_eq(da,0)), Bool.and(U32.is_eq(se,0), U32.is_eq(ns,0)))

def dur_is_zero(+p: DurationParts) -> Bool:
  match p:
    case dur_parts{_, mo, da, se, ns}:
      dur_is_zero_parts(mo, da, se, ns)

def dur_negate(+p: DurationParts) -> DurationParts:
  match p:
    case dur_parts{neg, mo, da, se, ns}:
      Bool.pick(DurationParts, dur_is_zero_parts(mo, da, se, ns),
        dur_parts{False{}, 0, 0, 0, 0},
        dur_parts{Bool.not(neg), mo, da, se, ns})

def trim_trailing_zeros_go(+len: Nat, +s: String) -> String:
  match len:
    case 0n:
      "0"
    case 1n+p:
      Bool.pick(String, String.ends_with(s, "0"),
        trim_trailing_zeros_go(p, String.take(s, p)),
        s)

def trim_trailing_zeros(+s: String) -> String:
  trim_trailing_zeros_go(String.length(s), s)

def pad9_fill_u32(+rem: Nat, +s: String) -> String:
  match rem:
    case 0n:
      s
    case 1n+p:
      pad9_fill_u32(p, String.append("0", s))

def pad9_u32(+s: String) -> String:
  pad9_fill_u32(Nat.sub(9n, String.length(s)), s)

def dur_fmt_nanos(+ns: U32) -> String:
  trim_trailing_zeros(pad9_u32(U32.show(ns)))

def dur_fmt_secs(+s: U32, +ns: U32) -> String:
  Bool.pick(String, U32.is_eq(ns, 0),
    U32.show(s),
    String.append(U32.show(s), String.append(".", dur_fmt_nanos(ns))))

def dur_fmt_u32(+v: U32, +suffix: String, +sign: String) -> String:
  Bool.pick(String, U32.is_eq(v, 0), "", String.append(sign, String.append(U32.show(v), suffix)))

def duration_format_time(+out: String, +sign: String, +has_time: Bool, +hours: U32, +mins: U32, +s: U32, +nanos: U32) -> String:
  +out2 = Bool.pick(String, has_time, String.append(out, "T"), out)
  +out2 = String.append(out2, dur_fmt_u32(hours, "H", sign))
  +out2 = String.append(out2, dur_fmt_u32(mins, "M", sign))
  +out2 = Bool.pick(String, Bool.or(Bool.not(U32.is_eq(s,0)), Bool.not(U32.is_eq(nanos,0))),
    String.append(out2, String.append(sign, String.append(dur_fmt_secs(s, nanos), "S"))),
    out2)
  Bool.pick(String, String.eq(out2, "P"),
    "PT0S",
    out2)

def duration_format_parts_nonzero(+neg: Bool, +months: U32, +days: U32, +secs: U32, +nanos: U32) -> String:
  +years = U32.div(months, 12)
  +mons = U32.mod(months, 12)
  +hours = U32.div(secs, 3600)
  +mins = U32.div(U32.mod(secs, 3600), 60)
  +s = U32.mod(secs, 60)
  +sign = Bool.pick(String, neg, "-", "")
  +out = String.append("", "P")
  +out = String.append(out, dur_fmt_u32(years, "Y", sign))
  +out = String.append(out, dur_fmt_u32(mons, "M", sign))
  +out = String.append(out, dur_fmt_u32(days, "D", sign))
  +has_time = Bool.or(Bool.not(U32.is_eq(hours,0)), Bool.or(Bool.not(U32.is_eq(mins,0)), Bool.or(Bool.not(U32.is_eq(s,0)), Bool.not(U32.is_eq(nanos,0)))))
  duration_format_time(out, sign, has_time, hours, mins, s, nanos)

def duration_format_parts(+neg: Bool, +months: U32, +days: U32, +secs: U32, +nanos: U32) -> String:
  Bool.pick(String, Bool.and(U32.is_eq(months,0), Bool.and(U32.is_eq(days,0), Bool.and(U32.is_eq(secs,0), U32.is_eq(nanos,0)))),
    "PT0S",
    duration_format_parts_nonzero(neg, months, days, secs, nanos))

def duration_strip_component_minus_go(+text: String, +out: String, +has_minus: Bool, +has_plus: Bool, +in_neg: Bool) -> Pair(String, Pair(Bool, Bool)):
  match text:
    case SNil{}:
      (out, (has_minus, has_plus))
    case SCon{c, rest}:
      Bool.pick(Pair(String, Pair(Bool, Bool)), U32.is_eq(Char.to_u32(c), Char.to_u32('-')),
        duration_strip_component_minus_go(rest, out, True{}, has_plus, True{}),
        Bool.pick(Pair(String, Pair(Bool, Bool)), is_digit_char(c),
          duration_strip_component_minus_go(rest, String.append(out, SCon{c, SNil{}}), has_minus, Bool.or(has_plus, Bool.not(in_neg)), in_neg),
          Bool.pick(Pair(String, Pair(Bool, Bool)), U32.is_eq(Char.to_u32(c), Char.to_u32('.')),
            duration_strip_component_minus_go(rest, String.append(out, SCon{c, SNil{}}), has_minus, has_plus, in_neg),
            duration_strip_component_minus_go(rest, String.append(out, SCon{c, SNil{}}), has_minus, has_plus, False{}))))

def duration_canonical_body(+s: String, res: Pair(String, Pair(Bool, Bool))) -> String:
  match res:
    case (body, flags):
      match flags:
        case (has_minus, has_plus):
          Bool.pick(String, Bool.and(has_minus, Bool.not(has_plus)),
            String.append("-P", body),
            s)

def duration_canonical_string(+s: String) -> String:
  match s:
    case SNil{}: s
    case SCon{'-', SCon{'P', rest}}:
      s
    case SCon{'P', rest}:
      duration_canonical_body(s, duration_strip_component_minus_go(rest, "", False{}, False{}, False{}))
    case _:
      s

def duration_eq(+a: String, +b: String) -> Bool:
  Bool.pick(Bool, String.eq(a, b),
    True{},
    String.eq(duration_canonical_string(a), duration_canonical_string(b)))

def duration_format(+p: DurationParts) -> String:
  match p:
    case dur_parts{neg, months, days, secs, nanos}:
      duration_format_parts(neg, months, days, secs, nanos)

# --- Duration parsing --------------------------------------------------------

def dur_frac_nanos(+frac: U32, +frac_div: U32) -> U32:
  Bool.pick(U32, U32.is_eq(frac, 0), 0, U32.mul(frac, U32.div(1000000000, frac_div)))

type DurParseMode is Data:
  dur_body{}
  dur_num{int_acc: U32, has_frac: Bool, frac: U32, frac_div: U32}

def duration_parse_go(+text: String, +neg: Bool, +months: U32, +days: U32, +secs: U32, +nanos: U32, +in_time: Bool, +mode: DurParseMode) -> Maybe<&2, DurationParts>:
  match text:
    case SNil{}:
      match mode:
        case dur_body{}:
          Some{dur_parts{neg, months, days, secs, nanos}}
        case dur_num{_, _, _, _}:
          None{}
    case SCon{c, rest}:
      match mode:
        case dur_body{}:
          Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('T')),
            duration_parse_go(rest, neg, months, days, secs, nanos, True{}, dur_body{}),
            Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('-')),
              duration_parse_go(rest, True{}, months, days, secs, nanos, in_time, dur_body{}),
              Bool.pick(Maybe<&2, DurationParts>, is_digit_char(c),
                duration_parse_go(rest, neg, months, days, secs, nanos, in_time, dur_num{digit_u32(c), False{}, 0, 1}),
                Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('.')),
                  duration_parse_go(rest, neg, months, days, secs, nanos, in_time, dur_num{0, True{}, 0, 1}),
                  None{}))))
        case dur_num{int_acc, has_frac, frac, frac_div}:
          Bool.pick(Maybe<&2, DurationParts>, is_digit_char(c),
            Bool.pick(Maybe<&2, DurationParts>, has_frac,
              duration_parse_go(rest, neg, months, days, secs, nanos, in_time, dur_num{int_acc, True{}, U32.add(U32.mul(frac,10), digit_u32(c)), U32.mul(frac_div,10)}),
              duration_parse_go(rest, neg, months, days, secs, nanos, in_time, dur_num{U32.add(U32.mul(int_acc,10), digit_u32(c)), False{}, frac, frac_div})),
            Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('.')),
              duration_parse_go(rest, neg, months, days, secs, nanos, in_time, dur_num{int_acc, True{}, frac, frac_div}),
              Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('Y')),
                duration_parse_go(rest, neg, U32.add(months, U32.mul(int_acc,12)), days, secs, nanos, in_time, dur_body{}),
                Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('M')),
                  Bool.pick(Maybe<&2, DurationParts>, in_time,
                    duration_parse_go(rest, neg, months, days, U32.add(secs, U32.mul(int_acc,60)), nanos, in_time, dur_body{}),
                    duration_parse_go(rest, neg, U32.add(months, int_acc), days, secs, nanos, in_time, dur_body{})),
                  Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('W')),
                    duration_parse_go(rest, neg, months, U32.add(days, U32.mul(int_acc,7)), secs, nanos, in_time, dur_body{}),
                    Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('D')),
                      duration_parse_go(rest, neg, months, U32.add(days, int_acc), secs, nanos, in_time, dur_body{}),
                      Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('H')),
                        duration_parse_go(rest, neg, months, days, U32.add(secs, U32.mul(int_acc,3600)), nanos, in_time, dur_body{}),
                        Bool.pick(Maybe<&2, DurationParts>, U32.is_eq(Char.to_u32(c), Char.to_u32('S')),
                          duration_parse_go(rest, neg, months, days, U32.add(secs, int_acc), U32.add(nanos, dur_frac_nanos(frac, frac_div)), in_time, dur_body{}),
                          None{}))))))))

def duration_parse(+text: String) -> Maybe<&2, DurationParts>:
  match text:
    case SNil{}: None{}
    case SCon{'P', rest}: duration_parse_go(rest, False{}, 0, 0, 0, 0, False{}, dur_body{})
    case SCon{'-', SCon{'P', rest}}: duration_parse_go(rest, True{}, 0, 0, 0, 0, False{}, dur_body{})
    case _: None{}

# --- Duration from map -------------------------------------------------------

def dur_f32_floor_u32(+x: FL.F64) -> U32:
  FL.to_u32(x)

def dur_f32_frac(+x: FL.F64) -> FL.F64:
  FL.sub(x, FL.from_u32(FL.to_u32(x)))

def dur_sign_i32(+neg: Bool, +v: U32) -> A.CypherValue:
  Bool.pick(A.CypherValue, U32.is_eq(v, 0),
    A.cypher_integer{0},
    Bool.pick(A.CypherValue, neg, A.cypher_negative_integer{v}, A.cypher_integer{v}))

type U64Parts is Data:
  u64p{hi: U32, lo: U32}

def u64_add_u32(+p: U64Parts, +v: U32) -> U64Parts:
  match p:
    case u64p{hi, lo}:
      +lo2 = U32.add(lo, v)
      +carry = Bool.pick(U32, u32_lt(lo2, lo), 1, 0)
      u64p{U32.add(hi, carry), lo2}

def u32_mul_u32_u64(+a: U32, +b: U32) -> U64Parts:
  +ah = (a >> 16n : U32)
  +al = U32.mod(a, 65536)
  +bh = (b >> 16n : U32)
  +bl = U32.mod(b, 65536)
  +p0 = U32.mul(al, bl)
  +p1 = U32.mul(ah, bl)
  +p2 = U32.mul(al, bh)
  +p3 = U32.mul(ah, bh)
  +mid = U32.add(p1, p2)
  +mid_carry = Bool.pick(U32, u32_lt(mid, p1), 65536, 0)
  +mid_lo = (mid << 16n : U32)
  +mid_hi = U32.add((mid >> 16n : U32), mid_carry)
  +lo = U32.add(p0, mid_lo)
  +carry = Bool.pick(U32, u32_lt(lo, p0), 1, 0)
  u64p{U32.add(U32.add(p3, mid_hi), carry), lo}

def duration_total_nanos_u64(+secs: U32, +nanos: U32) -> U64Parts:
  u64_add_u32(u32_mul_u32_u64(secs, 1000000000), nanos)

def duration_total_micros_u64(+secs: U32, +nanos: U32) -> U64Parts:
  u64_add_u32(u32_mul_u32_u64(secs, 1000000), U32.div(nanos, 1000))

def duration_total_millis_u64(+secs: U32, +nanos: U32) -> U64Parts:
  u64_add_u32(u32_mul_u32_u64(secs, 1000), U32.div(nanos, 1000000))

def u64_to_cypher_int(+neg: Bool, +p: U64Parts) -> A.CypherValue:
  match p:
    case u64p{hi, lo}:
      Bool.pick(A.CypherValue, U32.is_eq(hi, 0),
        dur_sign_i32(neg, lo),
        A.cypher_wide_integer{neg, hi, lo})

def duration_from_map_norm(+neg: Bool, +months: U32, +days: U32, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  +carry_s = U32.div(nanos, 1000000000)
  +ns2 = U32.mod(nanos, 1000000000)
  Some{duration_format(dur_parts{neg, months, days, U32.add(secs, carry_s), ns2})}

def duration_map_all_int(+entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      True{}
    case A.cypher_map_entry{_, v} <> rest:
      match v:
        case A.cypher_integer{_}:
          duration_map_all_int(rest)
        case A.cypher_negative_integer{_}:
          duration_map_all_int(rest)
        case _:
          False{}

def duration_from_map_parts_int(+entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  +years = or_u32(map_get_u32(entries, "years"), 0)
  +months = or_u32(map_get_u32(entries, "months"), 0)
  +weeks = or_u32(map_get_u32(entries, "weeks"), 0)
  +days = or_u32(map_get_u32(entries, "days"), 0)
  +hours = or_u32(map_get_u32(entries, "hours"), 0)
  +mins = or_u32(map_get_u32(entries, "minutes"), 0)
  +secs = or_u32(map_get_u32(entries, "seconds"), 0)
  +millis = or_u32(map_get_u32(entries, "milliseconds"), 0)
  +micros = or_u32(map_get_u32(entries, "microseconds"), 0)
  +nanos = or_u32(map_get_u32(entries, "nanoseconds"), 0)
  +total_months = U32.add(U32.mul(years, 12), months)
  +total_days = U32.add(U32.mul(weeks, 7), days)
  +total_secs = U32.add(U32.add(U32.mul(hours, 3600), U32.mul(mins, 60)), secs)
  +total_nanos = U32.add(U32.add(U32.mul(millis, 1000000), U32.mul(micros, 1000)), nanos)
  duration_from_map_norm(False{}, total_months, total_days, total_secs, total_nanos)

def duration_from_map_parts_f32(+entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  +years = or_f32(map_get_f32(entries, "years"), FL.F64{0, 0})
  +months = or_f32(map_get_f32(entries, "months"), FL.F64{0, 0})
  +weeks = or_f32(map_get_f32(entries, "weeks"), FL.F64{0, 0})
  +days = or_f32(map_get_f32(entries, "days"), FL.F64{0, 0})
  +hours = or_f32(map_get_f32(entries, "hours"), FL.F64{0, 0})
  +mins = or_f32(map_get_f32(entries, "minutes"), FL.F64{0, 0})
  +secs = or_f32(map_get_f32(entries, "seconds"), FL.F64{0, 0})
  +millis = or_f32(map_get_f32(entries, "milliseconds"), FL.F64{0, 0})
  +micros = or_f32(map_get_f32(entries, "microseconds"), FL.F64{0, 0})
  +nanos = or_f32(map_get_f32(entries, "nanoseconds"), FL.F64{0, 0})
  +total_months_f = FL.add(FL.mul(years, FL.F64{1076363264, 0}), months)
  +whole_months = dur_f32_floor_u32(total_months_f)
  +frac_months = dur_f32_frac(total_months_f)
  +total_days_f = FL.add(FL.add(FL.mul(weeks, FL.F64{1075576832, 0}), days), FL.mul(frac_months, FL.F64{1077833687, 171798692}))
  +whole_days = dur_f32_floor_u32(total_days_f)
  +frac_days = dur_f32_frac(total_days_f)
  +total_secs_f = FL.add(FL.add(FL.add(FL.mul(hours, FL.F64{1085022208, 0}), FL.mul(mins, FL.F64{1078853632, 0})), secs), FL.mul(frac_days, FL.F64{1089804288, 0}))
  +whole_secs = dur_f32_floor_u32(total_secs_f)
  +frac_secs = dur_f32_frac(total_secs_f)
  +total_nanos_f = FL.add(FL.add(FL.add(FL.mul(millis, FL.F64{1093567616, 0}), FL.mul(micros, FL.F64{1083129856, 0})), nanos), FL.mul(frac_secs, FL.F64{1104006501, 0}))
  +whole_nanos = FL.to_u32(FL.add(total_nanos_f, FL.F64{1071644672, 0}))
  duration_from_map_norm(False{}, whole_months, whole_days, whole_secs, whole_nanos)

def duration_from_map_parts(+entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, duration_map_all_int(entries),
    duration_from_map_parts_int(entries),
    duration_from_map_parts_f32(entries))

def duration_from_map_entries(+entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, String>:
  duration_from_map_parts(entries)

# --- Duration properties -----------------------------------------------------

def dur_nanos_remainder(+neg: Bool, +nanos: U32) -> U32:
  Bool.pick(U32, Bool.and(neg, Bool.not(U32.is_eq(nanos, 0))),
    U32.sub(1000000000, nanos),
    nanos)

def dur_total_secs_floor(+neg: Bool, +secs: U32, +nanos: U32) -> Pair(Bool, U32):
  Bool.pick(Pair(Bool, U32), Bool.and(neg, Bool.not(U32.is_eq(nanos, 0))),
    (True{}, U32.add(secs, 1)),
    (neg, secs))

def dur_total_nanos_floor_u64(+neg: Bool, +secs: U32, +nanos: U32) -> Pair(Bool, U64Parts):
  Bool.pick(Pair(Bool, U64Parts), Bool.and(neg, Bool.not(U32.is_eq(nanos, 0))),
    (True{}, duration_total_nanos_u64(U32.add(secs, 1), U32.sub(1000000000, nanos))),
    (neg, duration_total_nanos_u64(secs, nanos)))

def dur_signed_u32_total(+neg: Bool, +v: U32) -> A.CypherValue:
  Bool.pick(A.CypherValue, U32.is_eq(v, 0),
    A.cypher_integer{0},
    dur_sign_i32(neg, v))

def dur_signed_secs_total_p(p: Pair(Bool, U32)) -> A.CypherValue:
  match p:
    case (n, v): dur_signed_u32_total(n, v)

def dur_signed_secs_total(+neg: Bool, +secs: U32, +nanos: U32) -> A.CypherValue:
  dur_signed_secs_total_p(dur_total_secs_floor(neg, secs, nanos))

def dur_signed_nanos_total_p(p: Pair(Bool, U64Parts)) -> A.CypherValue:
  match p:
    case (n, v): u64_to_cypher_int(n, v)

def dur_signed_nanos_total(+neg: Bool, +secs: U32, +nanos: U32) -> A.CypherValue:
  dur_signed_nanos_total_p(dur_total_nanos_floor_u64(neg, secs, nanos))

def duration_property_go(+neg: Bool, +months: U32, +days: U32, +secs: U32, +nanos: U32, +key: String) -> Maybe<&2, A.CypherValue>:
  +total_months = months
  +total_days = days
  +total_secs = secs
  +total_hours = U32.div(secs, 3600)
  +total_minutes = U32.div(secs, 60)
  +total_millis = U32.add(U32.mul(secs, 1000), U32.div(nanos, 1000000))
  +total_micros = U32.add(U32.mul(secs, 1000000), U32.div(nanos, 1000))
  +nanos_rem = dur_nanos_remainder(neg, nanos)
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "years"),
    Some{dur_sign_i32(neg, U32.div(months, 12))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "quarters"),
    Some{dur_sign_i32(neg, U32.div(months, 3))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "months"),
    Some{dur_sign_i32(neg, total_months)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "weeks"),
    Some{dur_sign_i32(neg, U32.div(days, 7))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "days"),
    Some{dur_sign_i32(neg, total_days)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "hours"),
    Some{dur_sign_i32(neg, total_hours)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "minutes"),
    Some{dur_sign_i32(neg, total_minutes)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "seconds"),
    Some{dur_signed_secs_total(neg, secs, nanos)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "milliseconds"),
    Some{dur_sign_i32(neg, total_millis)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "microseconds"),
    Some{dur_sign_i32(neg, total_micros)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "nanoseconds"),
    Some{u64_to_cypher_int(neg, duration_total_nanos_u64(secs, nanos))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "quartersOfYear"),
    Some{dur_sign_i32(neg, U32.div(U32.mod(months, 12), 3))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "monthsOfQuarter"),
    Some{dur_sign_i32(neg, U32.mod(months, 3))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "monthsOfYear"),
    Some{dur_sign_i32(neg, U32.mod(months, 12))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "daysOfWeek"),
    Some{dur_sign_i32(neg, U32.mod(days, 7))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "minutesOfHour"),
    Some{dur_sign_i32(neg, U32.mod(U32.div(secs, 60), 60))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "secondsOfMinute"),
    Some{dur_sign_i32(neg, U32.mod(secs, 60))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "millisecondsOfSecond"),
    Some{A.cypher_integer{U32.div(nanos_rem, 1000000)}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "microsecondsOfSecond"),
    Some{A.cypher_integer{U32.mod(U32.div(nanos_rem, 1000), 1000000)}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "nanosecondsOfSecond"),
    Some{A.cypher_integer{nanos_rem}},
    None{}))))))))))))))))))))

def duration_property_parts(+p: DurationParts, +key: String) -> Maybe<&2, A.CypherValue>:
  match p:
    case dur_parts{neg, months, days, secs, nanos}:
      duration_property_go(neg, months, days, secs, nanos, key)

def duration_property_parsed(+opt: Maybe<&2, DurationParts>, +key: String) -> Maybe<&2, A.CypherValue>:
  match opt:
    case None{}: None{}
    case Some{p}: duration_property_parts(p, key)

def duration_property(+text: String, +key: String) -> Maybe<&2, A.CypherValue>:
  duration_property_parsed(duration_parse(text), key)

def temporal_property_get(+value: A.CypherValue, +key: String) -> Maybe<&2, A.CypherValue>:
  match value:
    case A.cypher_date{text}:
      date_property(text, key)
    case A.cypher_local_datetime{text}:
      temporal_property_date_or_time(date_property(text, key), text, key)
    case A.cypher_datetime{text}:
      temporal_property_date_or_time(date_property(text, key), text, key)
    case A.cypher_local_time{text}:
      time_property(text, key)
    case A.cypher_time{text}:
      time_property(text, key)
    case A.cypher_duration{text}:
      duration_property(text, key)
    case _:
      None{}


# --- Temporal arithmetic -----------------------------------------------------

def add_months_clamped(+y: U32, +m: U32, +d: U32, +months_add: U32, +sub: Bool) -> DateParts:
  +total = U32.add(U32.mul(y, 12), U32.sub(m, 1))
  +total2 = Bool.pick(U32, sub,
    Bool.pick(U32, u32_gt(U32.add(months_add, 1), total), 0, U32.sub(total, months_add)),
    U32.add(total, months_add))
  +ny = U32.div(total2, 12)
  +nm = U32.add(U32.mod(total2, 12), 1)
  +dim = days_in_month(ny, nm)
  date_parts{ny, nm, Bool.pick(U32, u32_gt(d, dim), dim, d)}

def date_next_day_parts_dp(+dp: DateParts) -> DateParts:
  match dp:
    case date_parts{y, m, d}:
      date_next_day_parts(y, m, d)

def date_prev_day_parts_dp(+dp: DateParts) -> DateParts:
  match dp:
    case date_parts{y, m, d}:
      date_prev_day_parts(y, m, d)

def add_days_nat_dp(+n: Nat, +dp: DateParts, +sub: Bool) -> DateParts:
  match n:
    case 0n:
      dp
    case 1n+p:
      match sub:
        case True{}:
          add_days_nat_dp(p, date_prev_day_parts_dp(dp), True{})
        case False{}:
          add_days_nat_dp(p, date_next_day_parts_dp(dp), False{})

def add_days_to_date(+y: U32, +m: U32, +d: U32, +days_add: U32, +sub: Bool) -> DateParts:
  add_days_nat_dp(U32.to_nat(days_add), date_parts{y, m, d}, sub)

def add_duration_to_date_fmt(+dp: DateParts) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      Some{format_date(y, m, d)}

def add_duration_to_date_days(+dp: DateParts, +days: U32, +sub: Bool) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      add_duration_to_date_fmt(add_days_to_date(y, m, d, days, sub))

def add_duration_to_date_months(+y: U32, +m: U32, +d: U32, +months: U32, +days: U32, +sub: Bool) -> Maybe<&2, String>:
  add_duration_to_date_days(add_months_clamped(y, m, d, months, sub), days, sub)

def add_duration_to_date_apply(+dp: DateParts, +dur: DurationParts, +sub: Bool) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      match dur:
        case dur_parts{neg, months, days, _, _}:
          +do_sub = Bool.pick(Bool, neg, Bool.not(sub), sub)
          add_duration_to_date_months(y, m, d, months, days, do_sub)

def add_duration_to_date_dur(+dp: DateParts, +dur_opt: Maybe<&2, DurationParts>, +sub: Bool) -> Maybe<&2, String>:
  match dur_opt:
    case None{}: None{}
    case Some{dur}: add_duration_to_date_apply(dp, dur, sub)

def add_duration_to_date_dp(+dp_opt: Maybe<&2, DateParts>, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match dp_opt:
    case None{}: None{}
    case Some{dp}: add_duration_to_date_dur(dp, duration_parse(dur_text), sub)

def add_duration_to_date_text(+date_text: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  add_duration_to_date_dp(parse_date_string(date_text), dur_text, sub)

def u32_gte(+a: U32, +b: U32) -> Bool:
  Bool.or(u32_gt(a, b), U32.is_eq(a, b))

# --- more temporal arithmetic: time/datetime/duration ------------------------

type TimeCarry is Data:
  time_carry{day_delta: U32, day_sub: Bool, hour: U32, minute: U32, second: U32, nanos: U32}

def time_from_secs_nanos(+s: U32, +ns: U32) -> Pair(U32, Pair(U32, Pair(U32, U32))):
  +hh = U32.div(s, 3600)
  +mm = U32.mod(U32.div(s, 60), 60)
  +ss = U32.mod(s, 60)
  (hh, (mm, (ss, ns)))

def mk_time_carry(+day_delta: U32, +day_sub: Bool, p: Pair(U32, Pair(U32, Pair(U32, U32)))) -> TimeCarry:
  match p:
    case (hh, rest1):
      match rest1:
        case (mm, rest2):
          match rest2:
            case (ss, ns):
              time_carry{day_delta, day_sub, hh, mm, ss, ns}

def add_time_add(+base_s: U32, +base_ns: U32, +dsecs: U32, +dnanos: U32) -> TimeCarry:
  +ns = U32.add(base_ns, dnanos)
  +carry = U32.div(ns, 1000000000)
  +ns2 = U32.mod(ns, 1000000000)
  +s = U32.add(U32.add(base_s, dsecs), carry)
  +day = U32.div(s, 86400)
  +s2 = U32.mod(s, 86400)
  mk_time_carry(day, False{}, time_from_secs_nanos(s2, ns2))

def add_time_sub_daycarry(+base_s: U32, +ns: U32, +dsecs: U32) -> TimeCarry:
  +diff = U32.sub(dsecs, base_s)
  +day = U32.div(U32.add(diff, 86399), 86400)
  +rem = U32.mod(diff, 86400)
  +s2 = Bool.pick(U32, U32.is_eq(rem, 0), 0, U32.sub(86400, rem))
  +day2 = Bool.pick(U32, U32.is_eq(rem, 0), day, day)
  mk_time_carry(day2, True{}, time_from_secs_nanos(s2, ns))

def add_time_sub_secs(+base_s: U32, +ns: U32, +dsecs: U32) -> TimeCarry:
  Bool.pick(TimeCarry, u32_gt(dsecs, base_s),
    add_time_sub_daycarry(base_s, ns, dsecs),
    mk_time_carry(0, False{}, time_from_secs_nanos(U32.sub(base_s, dsecs), ns)))

def add_time_sub_borrow(+base_s: U32, +base_ns: U32, +dsecs: U32, +dnanos: U32) -> TimeCarry:
  +ns2 = U32.sub(U32.add(base_ns, 1000000000), dnanos)
  add_time_sub_secs(base_s, ns2, U32.add(dsecs, 1))

def add_time_sub_noborrow(+base_s: U32, +base_ns: U32, +dsecs: U32, +dnanos: U32) -> TimeCarry:
  add_time_sub_secs(base_s, U32.sub(base_ns, dnanos), dsecs)

def add_time_sub(+base_s: U32, +base_ns: U32, +dsecs: U32, +dnanos: U32) -> TimeCarry:
  Bool.pick(TimeCarry, u32_gt(dnanos, base_ns),
    add_time_sub_borrow(base_s, base_ns, dsecs, dnanos),
    add_time_sub_noborrow(base_s, base_ns, dsecs, dnanos))

def add_time_components_carry(+h: U32, +mi: U32, +sec: U32, +nanos: U32, +dsecs: U32, +dnanos: U32, +sub: Bool) -> TimeCarry:
  +base_s = time_total_secs(h, mi, sec)
  Bool.pick(TimeCarry, sub,
    add_time_sub(base_s, nanos, dsecs, dnanos),
    add_time_add(base_s, nanos, dsecs, dnanos))

# localtime +/- duration
def add_dur_lt_fmt(+tc: TimeCarry) -> Maybe<&2, String>:
  match tc:
    case time_carry{_, _, hh, mm, ss, ns}:
      Some{format_time(hh, mm, ss, ns)}

def add_dur_lt_apply(+tp: TimeParts, +dur: DurationParts, +sub: Bool) -> Maybe<&2, String>:
  match tp:
    case time_parts{h, mi, sec, nanos}:
      match dur:
        case dur_parts{neg, _, _, dsecs, dnanos}:
          +do_sub = Bool.pick(Bool, neg, Bool.not(sub), sub)
          add_dur_lt_fmt(add_time_components_carry(h, mi, sec, nanos, dsecs, dnanos, do_sub))

def add_dur_lt_dur(+tp: TimeParts, +dur_opt: Maybe<&2, DurationParts>, +sub: Bool) -> Maybe<&2, String>:
  match dur_opt:
    case None{}: None{}
    case Some{dur}: add_dur_lt_apply(tp, dur, sub)

def add_dur_lt_tp(+tp_opt: Maybe<&2, TimeParts>, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match tp_opt:
    case None{}: None{}
    case Some{tp}: add_dur_lt_dur(tp, duration_parse(dur_text), sub)

def add_duration_to_local_time_text(+time_text: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  add_dur_lt_tp(parse_time_string(time_text), dur_text, sub)

# time +/- duration (preserve timezone)
def add_dur_time_tz(+base: String, p: Pair(String, String)) -> Maybe<&2, String>:
  match p:
    case (_, +tz):
      Some{String.append(base, Bool.pick(String, String.eq(tz, ""), "", tz))}

def add_dur_time_fmt(+tc: TimeCarry, +time_text: String) -> Maybe<&2, String>:
  match tc:
    case time_carry{_, _, hh, mm, ss, ns}:
      add_dur_time_tz(format_time(hh, mm, ss, ns), split_time_tz(time_text))

def add_dur_time_apply(+tp: TimeParts, +time_text: String, +dur: DurationParts, +sub: Bool) -> Maybe<&2, String>:
  match tp:
    case time_parts{h, mi, sec, nanos}:
      match dur:
        case dur_parts{neg, _, _, dsecs, dnanos}:
          +do_sub = Bool.pick(Bool, neg, Bool.not(sub), sub)
          add_dur_time_fmt(add_time_components_carry(h, mi, sec, nanos, dsecs, dnanos, do_sub), time_text)

def add_dur_time_dur(+tp: TimeParts, +time_text: String, +dur_opt: Maybe<&2, DurationParts>, +sub: Bool) -> Maybe<&2, String>:
  match dur_opt:
    case None{}: None{}
    case Some{dur}: add_dur_time_apply(tp, time_text, dur, sub)

def add_dur_time_tp(+tp_opt: Maybe<&2, TimeParts>, +time_text: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match tp_opt:
    case None{}: None{}
    case Some{tp}: add_dur_time_dur(tp, time_text, duration_parse(dur_text), sub)

def add_duration_to_time_text(+time_text: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  add_dur_time_tp(parse_time_string(time_text), time_text, dur_text, sub)

# localdatetime +/- duration
def add_dur_ldt_fmt(+dp: DateParts, +hh: U32, +mm: U32, +ss: U32, +ns: U32) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      Some{String.append(format_date(y, m, d), String.append("T", format_time(hh, mm, ss, ns)))}

def add_dur_ldt_carry(+dp: DateParts, +tc: TimeCarry) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      match tc:
        case time_carry{day_delta, day_sub, hh, mm, ss, ns}:
          add_dur_ldt_fmt(add_days_to_date(y, m, d, day_delta, day_sub), hh, mm, ss, ns)

def add_dur_ldt_time(+dp: DateParts, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +dsecs: U32, +dnanos: U32, +sub: Bool) -> Maybe<&2, String>:
  add_dur_ldt_carry(dp, add_time_components_carry(h, mi, sec, nanos, dsecs, dnanos, sub))

def add_dur_ldt_days(+dp: DateParts, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +days: U32, +dsecs: U32, +dnanos: U32, +sub: Bool) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      add_dur_ldt_time(add_days_to_date(y, m, d, days, sub), h, mi, sec, nanos, dsecs, dnanos, sub)

def add_dur_ldt_months(+y: U32, +m: U32, +d: U32, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +months: U32, +days: U32, +dsecs: U32, +dnanos: U32, +sub: Bool) -> Maybe<&2, String>:
  add_dur_ldt_days(add_months_clamped(y, m, d, months, sub), h, mi, sec, nanos, days, dsecs, dnanos, sub)

def add_dur_ldt_apply(+dp: DateParts, +tp: TimeParts, +dur: DurationParts, +sub: Bool) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      match tp:
        case time_parts{h, mi, sec, nanos}:
          match dur:
            case dur_parts{neg, months, days, dsecs, dnanos}:
              +do_sub = Bool.pick(Bool, neg, Bool.not(sub), sub)
              add_dur_ldt_months(y, m, d, h, mi, sec, nanos, months, days, dsecs, dnanos, do_sub)

def add_dur_ldt_dur(+dp: DateParts, +tp: TimeParts, +dur_opt: Maybe<&2, DurationParts>, +sub: Bool) -> Maybe<&2, String>:
  match dur_opt:
    case None{}: None{}
    case Some{dur}: add_dur_ldt_apply(dp, tp, dur, sub)

def add_dur_ldt_tp(+dp: DateParts, +tp_opt: Maybe<&2, TimeParts>, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match tp_opt:
    case None{}: None{}
    case Some{tp}: add_dur_ldt_dur(dp, tp, duration_parse(dur_text), sub)

def add_dur_ldt_dp(+dp_opt: Maybe<&2, DateParts>, +time_part: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match dp_opt:
    case None{}: None{}
    case Some{dp}: add_dur_ldt_tp(dp, parse_time_string(time_part), dur_text, sub)

def add_dur_ldt_split(+opt: Maybe<&2, StrPair>, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match opt:
    case None{}: None{}
    case Some{p}:
      match p:
        case sp{date_part, time_part}:
          add_dur_ldt_dp(parse_date_string(date_part), time_part, dur_text, sub)

def add_duration_to_localdatetime_text(+text: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  add_dur_ldt_split(split_once_char(text, 'T'), dur_text, sub)

# datetime +/- duration (preserve timezone)
def add_dur_dt_tz(+date_str: String, +time_str: String, p: Pair(String, String)) -> Maybe<&2, String>:
  match p:
    case (_, +tz):
      Some{String.append(date_str, String.append("T", String.append(time_str, Bool.pick(String, String.eq(tz, ""), "", tz))))}

def add_dur_dt_fmt(+dp: DateParts, +hh: U32, +mm: U32, +ss: U32, +ns: U32, +raw_time: String) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      add_dur_dt_tz(format_date(y, m, d), format_time(hh, mm, ss, ns), split_time_tz(raw_time))

def add_dur_dt_carry(+dp: DateParts, +tc: TimeCarry, +raw_time: String) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      match tc:
        case time_carry{day_delta, day_sub, hh, mm, ss, ns}:
          add_dur_dt_fmt(add_days_to_date(y, m, d, day_delta, day_sub), hh, mm, ss, ns, raw_time)

def add_dur_dt_time(+dp: DateParts, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +dsecs: U32, +dnanos: U32, +sub: Bool, +raw_time: String) -> Maybe<&2, String>:
  add_dur_dt_carry(dp, add_time_components_carry(h, mi, sec, nanos, dsecs, dnanos, sub), raw_time)

def add_dur_dt_days(+dp: DateParts, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +days: U32, +dsecs: U32, +dnanos: U32, +sub: Bool, +raw_time: String) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      add_dur_dt_time(add_days_to_date(y, m, d, days, sub), h, mi, sec, nanos, dsecs, dnanos, sub, raw_time)

def add_dur_dt_months(+y: U32, +m: U32, +d: U32, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +months: U32, +days: U32, +dsecs: U32, +dnanos: U32, +sub: Bool, +raw_time: String) -> Maybe<&2, String>:
  add_dur_dt_days(add_months_clamped(y, m, d, months, sub), h, mi, sec, nanos, days, dsecs, dnanos, sub, raw_time)

def add_dur_dt_apply(+dp: DateParts, +raw_time: String, +tp: TimeParts, +dur: DurationParts, +sub: Bool) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      match tp:
        case time_parts{h, mi, sec, nanos}:
          match dur:
            case dur_parts{neg, months, days, dsecs, dnanos}:
              +do_sub = Bool.pick(Bool, neg, Bool.not(sub), sub)
              add_dur_dt_months(y, m, d, h, mi, sec, nanos, months, days, dsecs, dnanos, do_sub, raw_time)

def add_dur_dt_dur(+dp: DateParts, +raw_time: String, +tp: TimeParts, +dur_opt: Maybe<&2, DurationParts>, +sub: Bool) -> Maybe<&2, String>:
  match dur_opt:
    case None{}: None{}
    case Some{dur}: add_dur_dt_apply(dp, raw_time, tp, dur, sub)

def add_dur_dt_tp(+dp: DateParts, +raw_time: String, +tp_opt: Maybe<&2, TimeParts>, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match tp_opt:
    case None{}: None{}
    case Some{tp}: add_dur_dt_dur(dp, raw_time, tp, duration_parse(dur_text), sub)

def add_dur_dt_dp(+dp_opt: Maybe<&2, DateParts>, +time_part: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match dp_opt:
    case None{}: None{}
    case Some{dp}: add_dur_dt_tp(dp, time_part, parse_time_string(time_part), dur_text, sub)

def add_dur_dt_split(+opt: Maybe<&2, StrPair>, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  match opt:
    case None{}: None{}
    case Some{p}:
      match p:
        case sp{date_part, time_part}:
          add_dur_dt_dp(parse_date_string(date_part), time_part, dur_text, sub)

def add_duration_to_datetime_text(+text: String, +dur_text: String, +sub: Bool) -> Maybe<&2, String>:
  add_dur_dt_split(split_once_char(text, 'T'), dur_text, sub)

# duration +/- duration
def add_durs_same(+neg: Bool, +lmo: U32, +lda: U32, +lse: U32, +lns: U32, +rmo: U32, +rda: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  +ns = U32.add(lns, rns)
  +carry = U32.div(ns, 1000000000)
  +ns2 = U32.mod(ns, 1000000000)
  +se = U32.add(U32.add(lse, rse), carry)
  Some{duration_format_parts(neg, U32.add(lmo, rmo), U32.add(lda, rda), se, ns2)}

def dur_time_gte(+lse: U32, +lns: U32, +rse: U32, +rns: U32) -> Bool:
  Bool.or(u32_gt(lse, rse), Bool.and(U32.is_eq(lse, rse), u32_gte(lns, rns)))

def dur_time_sub(+lse: U32, +lns: U32, +rse: U32, +rns: U32) -> Pair(U32, U32):
  Bool.pick(Pair(U32, U32), u32_gte(lns, rns),
    (U32.sub(lse, rse), U32.sub(lns, rns)),
    (U32.sub(U32.sub(lse, rse), 1), U32.sub(U32.add(lns, 1000000000), rns)))

def add_durs_diff_time_pos_pair(+neg: Bool, +mo: U32, +da: U32, p: Pair(U32, U32)) -> Maybe<&2, String>:
  match p:
    case (se, ns): Some{duration_format_parts(neg, mo, da, se, ns)}

def add_durs_diff_time_only_flip(+neg: Bool, +mo: U32, +se: U32, +ns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(mo, 0),
    Some{duration_format_parts(Bool.not(neg), 0, 0, se, ns)},
    None{})

def add_durs_diff_time_borrow_day_ok(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(ns, 0),
    Some{duration_format_parts(neg, mo, U32.sub(da, 1), U32.sub(86400, se), 0)},
    Some{duration_format_parts(neg, mo, U32.sub(da, 1), U32.sub(86399, se), U32.sub(1000000000, ns))})

def add_durs_diff_time_borrow_day(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, u32_gt(se, 86400),
    None{},
    Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(se, 86400), u32_gt(ns, 0)),
      None{},
      add_durs_diff_time_borrow_day_ok(neg, mo, da, se, ns)))

def add_durs_diff_time_borrow(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(da, 0),
    add_durs_diff_time_only_flip(neg, mo, se, ns),
    add_durs_diff_time_borrow_day(neg, mo, da, se, ns))

def add_durs_diff_time_borrow_pair(+neg: Bool, +mo: U32, +da: U32, p: Pair(U32, U32)) -> Maybe<&2, String>:
  match p:
    case (se, ns): add_durs_diff_time_borrow(neg, mo, da, se, ns)

def add_durs_diff_time(+neg: Bool, +mo: U32, +da: U32, +lse: U32, +lns: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, dur_time_gte(lse, lns, rse, rns),
    add_durs_diff_time_pos_pair(neg, mo, da, dur_time_sub(lse, lns, rse, rns)),
    add_durs_diff_time_borrow_pair(neg, mo, da, dur_time_sub(rse, rns, lse, lns)))

def add_durs_diff_time_only(+ln: Bool, +lse: U32, +lns: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, dur_time_gte(lse, lns, rse, rns),
    add_durs_diff_time_pos_pair(ln, 0, 0, dur_time_sub(lse, lns, rse, rns)),
    add_durs_diff_time_pos_pair(Bool.not(ln), 0, 0, dur_time_sub(rse, rns, lse, lns)))

def add_durs_diff_time_neg_day(+neg: Bool, +mo: U32, +d_diff: U32, +lse: U32, +lns: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  None{}

def add_durs_diff_mo_pos(+neg: Bool, +mo: U32, +lda: U32, +lse: U32, +lns: U32, +rda: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, u32_gt(lda, rda),
    add_durs_diff_time(neg, mo, U32.sub(lda, rda), lse, lns, rse, rns),
    Bool.pick(Maybe<&2, String>, u32_gt(rda, lda),
      add_durs_diff_time_neg_day(neg, mo, U32.sub(rda, lda), lse, lns, rse, rns),
      add_durs_diff_time(neg, mo, 0, lse, lns, rse, rns)))

def add_durs_diff_da(+ln: Bool, +lda: U32, +lse: U32, +lns: U32, +rda: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, u32_gt(lda, rda),
    add_durs_diff_time(ln, 0, U32.sub(lda, rda), lse, lns, rse, rns),
    Bool.pick(Maybe<&2, String>, u32_gt(rda, lda),
      add_durs_diff_time(Bool.not(ln), 0, U32.sub(rda, lda), rse, rns, lse, lns),
      add_durs_diff_time_only(ln, lse, lns, rse, rns)))

def add_durs_diff_mo(+ln: Bool, +lmo: U32, +lda: U32, +lse: U32, +lns: U32, +rmo: U32, +rda: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, u32_gt(lmo, rmo),
    add_durs_diff_mo_pos(ln, U32.sub(lmo, rmo), lda, lse, lns, rda, rse, rns),
    Bool.pick(Maybe<&2, String>, u32_gt(rmo, lmo),
      add_durs_diff_mo_pos(Bool.not(ln), U32.sub(rmo, lmo), rda, rse, rns, lda, lse, lns),
      add_durs_diff_da(ln, lda, lse, lns, rda, rse, rns)))

def add_durs_diff(+ln: Bool, +lmo: U32, +lda: U32, +lse: U32, +lns: U32, +rmo: U32, +rda: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  add_durs_diff_mo(ln, lmo, lda, lse, lns, rmo, rda, rse, rns)

def add_durs_norm(+ln: Bool, +lmo: U32, +lda: U32, +lse: U32, +lns: U32, +rn: Bool, +rmo: U32, +rda: U32, +rse: U32, +rns: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, Bool.not(Bool.xor(ln, rn)),
    add_durs_same(ln, lmo, lda, lse, lns, rmo, rda, rse, rns),
    add_durs_diff(ln, lmo, lda, lse, lns, rmo, rda, rse, rns))

def add_durs_apply(+l: DurationParts, +r: DurationParts, +sub: Bool) -> Maybe<&2, String>:
  match l:
    case dur_parts{ln, lmo, lda, lse, lns}:
      match r:
        case dur_parts{rn, rmo, rda, rse, rns}:
          +rsub = Bool.pick(Bool, sub, Bool.not(rn), rn)
          add_durs_norm(ln, lmo, lda, lse, lns, rsub, rmo, rda, rse, rns)

def add_durs_r(+l: DurationParts, +ropt: Maybe<&2, DurationParts>, +sub: Bool) -> Maybe<&2, String>:
  match ropt:
    case None{}: None{}
    case Some{r}: add_durs_apply(l, r, sub)

def add_durs_l(+lopt: Maybe<&2, DurationParts>, +right: String, +sub: Bool) -> Maybe<&2, String>:
  match lopt:
    case None{}: None{}
    case Some{l}: add_durs_r(l, duration_parse(right), sub)

def add_durations_text(+left: String, +right: String, +sub: Bool) -> Maybe<&2, String>:
  add_durs_l(duration_parse(left), right, sub)

# duration * number, duration / number
def duration_mul_mag(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +mag: U32, +nneg: Bool) -> Maybe<&2, String>:
  +rneg = Bool.pick(Bool, nneg, Bool.not(neg), neg)
  +ns_mul = U32.mul(ns, mag)
  +carry = U32.div(ns_mul, 1000000000)
  +ns2 = U32.mod(ns_mul, 1000000000)
  +se2 = U32.add(U32.mul(se, mag), carry)
  Some{duration_format_parts(rneg, U32.mul(mo, mag), U32.mul(da, mag), se2, ns2)}

def duration_div_mag_exact(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +mag: U32) -> Maybe<&2, String>:
  +se_q = U32.div(se, mag)
  +se_r = U32.mod(se, mag)
  +q1 = U32.div(1000000000, mag)
  +r1 = U32.mod(1000000000, mag)
  +ns_q = U32.add(U32.mul(se_r, q1), U32.div(U32.add(U32.mul(se_r, r1), ns), mag))
  Some{duration_format_parts(neg, mo, da, se_q, ns_q)}

def duration_div_inexact(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +mag: U32) -> Maybe<&2, String>:
  # truncating division with carry: 1 month = 30 days + 10h29m6s (37746s), 1 day = 86400s
  +mo_q = U32.div(mo, mag)
  +mo_r = U32.mod(mo, mag)
  +da2 = U32.add(da, U32.mul(mo_r, 30))
  +da_q = U32.div(da2, mag)
  +da_r = U32.mod(da2, mag)
  +se2 = U32.add(U32.add(se, U32.mul(mo_r, 37746)), U32.mul(da_r, 86400))
  +se_q = U32.div(se2, mag)
  +se_r2 = U32.mod(se2, mag)
  +q1 = U32.div(1000000000, mag)
  +r1 = U32.mod(1000000000, mag)
  +ns_q = U32.add(U32.mul(se_r2, q1), U32.div(U32.add(U32.mul(se_r2, r1), ns), mag))
  Some{duration_format_parts(neg, mo_q, da_q, se_q, ns_q)}

def duration_div_mag_ok(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +mag: U32) -> Maybe<&2, String>:
  +q1 = U32.div(1000000000, mag)
  +r1 = U32.mod(1000000000, mag)
  +se_r = U32.mod(se, mag)
  +ns_rem = U32.mod(U32.add(U32.mul(se_r, r1), ns), mag)
  Bool.pick(Maybe<&2, String>,
    Bool.and(U32.is_eq(U32.mod(mo, mag), 0),
    Bool.and(U32.is_eq(U32.mod(da, mag), 0),
             U32.is_eq(ns_rem, 0))),
    duration_div_mag_exact(neg, U32.div(mo, mag), U32.div(da, mag), se, ns, mag),
    duration_div_inexact(neg, mo, da, se, ns, mag))
def duration_mul_float_apply(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +p: U32, +q: U32) -> Maybe<&2, String>:
  +ns_mul = U32.mul(ns, p)
  +carry = U32.div(ns_mul, 1000000000)
  +ns2 = U32.mod(ns_mul, 1000000000)
  +se2 = U32.add(U32.mul(se, p), carry)
  duration_div_mag_exact(neg, U32.mul(mo, p), U32.mul(da, p), se2, ns2, q)

def duration_mul_float_ratio_go(+fuel: Nat, +neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +f: FL.F64, +q: U32, +p_r: FL.F64, +ok: Bool) -> Maybe<&2, String>:
  match fuel:
    case 0n:
      None{}
    case 1n+p:
      match ok:
        case True{}:
          duration_mul_float_apply(neg, mo, da, se, ns, FL.to_u32(p_r), q)
        case False{}:
          +q2 = U32.add(q, 1)
          +p_f2 = FL.mul(f, FL.from_u32(q2))
          +p_r2 = FL.round(p_f2)
          duration_mul_float_ratio_go(p, neg, mo, da, se, ns, f, q2, p_r2, FL.lt(FL.abs(FL.sub(p_f2, p_r2)), FL.F64{1058682594, 3944497965}))

def duration_mul_float_ratio(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +f: FL.F64, +q: U32) -> Maybe<&2, String>:
  +p_f = FL.mul(f, FL.from_u32(q))
  +p_r = FL.round(p_f)
  duration_mul_float_ratio_go(1001n, neg, mo, da, se, ns, f, q, p_r, FL.lt(FL.abs(FL.sub(p_f, p_r)), FL.F64{1058682594, 3944497965}))

def duration_mul_float_f32_pick(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +f: FL.F64, +neg_f: Bool) -> Maybe<&2, String>:
  match neg_f:
    case True{}:
      duration_mul_float_ratio(Bool.not(neg), mo, da, se, ns, FL.neg(f), 1)
    case False{}:
      duration_mul_float_ratio(neg, mo, da, se, ns, f, 1)

def duration_mul_float_f32(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +f: FL.F64) -> Maybe<&2, String>:
  duration_mul_float_f32_pick(neg, mo, da, se, ns, f, FL.lt(f, FL.F64{0, 0}))

def duration_mul_float(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +f: FL.F64) -> Maybe<&2, String>:
  duration_mul_float_f32(neg, mo, da, se, ns, f)

def duration_mul_num(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +n: A.CypherValue) -> Maybe<&2, String>:
  match n:
    case A.cypher_integer{v}:
      duration_mul_mag(neg, mo, da, se, ns, v, False{})
    case A.cypher_negative_integer{v}:
      duration_mul_mag(neg, mo, da, se, ns, v, True{})
    case A.cypher_float{f}:
      duration_mul_float(neg, mo, da, se, ns, f)
    case _:
      None{}

def duration_mul_apply(+d: DurationParts, +n: A.CypherValue) -> Maybe<&2, String>:
  match d:
    case dur_parts{neg, mo, da, se, ns}:
      duration_mul_num(neg, mo, da, se, ns, n)

def duration_mul_dur(+dopt: Maybe<&2, DurationParts>, +n: A.CypherValue) -> Maybe<&2, String>:
  match dopt:
    case None{}: None{}
    case Some{d}: duration_mul_apply(d, n)

def duration_mul_text(+dur_text: String, +n: A.CypherValue) -> Maybe<&2, String>:
  duration_mul_dur(duration_parse(dur_text), n)


def duration_div_mag(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +mag: U32, +nneg: Bool) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(mag, 0),
    None{},
    duration_div_mag_ok(Bool.pick(Bool, nneg, Bool.not(neg), neg), mo, da, se, ns, mag))

def duration_div_float_pick(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +f: FL.F64, +is_zero: Bool) -> Maybe<&2, String>:
  match is_zero:
    case True{}:
      None{}
    case False{}:
      duration_mul_float(neg, mo, da, se, ns, FL.div(FL.F64{1072693248, 0}, f))

def duration_div_float(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +f: FL.F64) -> Maybe<&2, String>:
  duration_div_float_pick(neg, mo, da, se, ns, f, FL.eq(f, FL.F64{0, 0}))

def duration_div_num(+neg: Bool, +mo: U32, +da: U32, +se: U32, +ns: U32, +n: A.CypherValue) -> Maybe<&2, String>:
  match n:
    case A.cypher_integer{v}:
      duration_div_mag(neg, mo, da, se, ns, v, False{})
    case A.cypher_negative_integer{v}:
      duration_div_mag(neg, mo, da, se, ns, v, True{})
    case A.cypher_float{f}:
      duration_div_float(neg, mo, da, se, ns, f)
    case _:
      None{}

def duration_div_apply(+d: DurationParts, +n: A.CypherValue) -> Maybe<&2, String>:
  match d:
    case dur_parts{neg, mo, da, se, ns}:
      duration_div_num(neg, mo, da, se, ns, n)

def duration_div_dur(+dopt: Maybe<&2, DurationParts>, +n: A.CypherValue) -> Maybe<&2, String>:
  match dopt:
    case None{}: None{}
    case Some{d}: duration_div_apply(d, n)

def duration_div_text(+dur_text: String, +n: A.CypherValue) -> Maybe<&2, String>:
  duration_div_dur(duration_parse(dur_text), n)

# --- duration.between / inMonths / inDays / inSeconds ------------------------

type SDur is Data:
  sdur{neg: Bool, months: U32, days: U32, secs: U32, nanos: U32}

def sdur_to_string(+d: SDur) -> String:
  match d:
    case sdur{neg, mo, da, se, ns}:
      duration_format_parts(neg, mo, da, se, ns)

def days_since_civil(+y: U32, +m: U32, +d: U32) -> U32:
  # days since 0000-03-01, algorithm by Howard Hinnant
  +y2 = Bool.pick(U32, u32_gt(3, m), U32.sub(y, 1), y)
  +era = U32.div(y2, 400)
  +yoe = U32.sub(y2, U32.mul(era, 400))
  +mp = Bool.pick(U32, u32_gt(m, 2), U32.sub(m, 3), U32.add(m, 9))
  +doy = U32.div(U32.sub(U32.add(U32.mul(153, mp), 2), 0), 5)
  +doy = U32.add(doy, U32.sub(d, 1))
  +doe = U32.sub(U32.add(U32.add(U32.mul(yoe, 365), U32.div(yoe, 4)), doy), U32.div(yoe, 100))
  U32.add(U32.mul(era, 146097), doe)

def civil_days_diff(+y1: U32, +m1: U32, +d1: U32, +y2: U32, +m2: U32, +d2: U32) -> Pair(Bool, U32):
  +a = days_since_civil(y1, m1, d1)
  +b = days_since_civil(y2, m2, d2)
  Bool.pick(Pair(Bool, U32), u32_gte(b, a), (False{}, U32.sub(b, a)), (True{}, U32.sub(a, b)))

def total_months_date(+y: U32, +mo: U32) -> U32:
  U32.add(U32.mul(y, 12), U32.sub(mo, 1))

def days_in_month_y(+y: U32, +mo: U32) -> U32:
  days_in_month(y, mo)

def months_days_diff_borrow1(+y1: U32, +mo1: U32, +da1: U32, +y2: U32, +mo2: U32, +da2: U32, +md: U32) -> Pair(U32, U32):
  +tm1 = total_months_date(y1, mo1)
  +prev_tm = U32.add(tm1, md)
  +prev_y = U32.div(prev_tm, 12)
  +prev_mo = U32.add(U32.mod(prev_tm, 12), 1)
  +dim = days_in_month_y(prev_y, prev_mo)
  (md, U32.add(U32.sub(dim, da1), da2))

def months_days_diff_borrow(+y1: U32, +mo1: U32, +da1: U32, +y2: U32, +mo2: U32, +da2: U32, +md: U32) -> Pair(U32, U32):
  Bool.pick(Pair(U32, U32), U32.is_eq(md, 0),
    (0, 0),
    months_days_diff_borrow1(y1, mo1, da1, y2, mo2, da2, U32.sub(md, 1)))

def months_days_diff_positive(+y1: U32, +mo1: U32, +da1: U32, +y2: U32, +mo2: U32, +da2: U32) -> Pair(U32, U32):
  +tm1 = total_months_date(y1, mo1)
  +tm2 = total_months_date(y2, mo2)
  +md = U32.sub(tm2, tm1)
  Bool.pick(Pair(U32, U32), u32_gte(da2, da1),
    (md, U32.sub(da2, da1)),
    months_days_diff_borrow(y1, mo1, da1, y2, mo2, da2, md))

def months_days_diff(+y1: U32, +mo1: U32, +da1: U32, +y2: U32, +mo2: U32, +da2: U32) -> Pair(Bool, Pair(U32, U32)):
  +d1 = days_since_civil(y1, mo1, da1)
  +d2 = days_since_civil(y2, mo2, da2)
  Bool.pick(Pair(Bool, Pair(U32, U32)), u32_gte(d2, d1),
    (False{}, months_days_diff_positive(y1, mo1, da1, y2, mo2, da2)),
    (True{}, months_days_diff_positive(y2, mo2, da2, y1, mo1, da1)))

def duration_between_ldt_borrow_day_md(+dneg: Bool, +mos: U32, +dys: U32, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  +rem_ns = Bool.pick(U32, U32.is_eq(nanos, 0), 0, U32.sub(1000000000, nanos))
  +rem_secs = Bool.pick(U32, U32.is_eq(nanos, 0), U32.sub(86400, secs), U32.sub(86399, secs))
  Some{duration_format_parts(dneg, mos, U32.sub(dys, 1), rem_secs, rem_ns)}

def duration_between_ldt_borrow_month1(+dneg: Bool, +mos: U32, +secs: U32, +nanos: U32, +ey: U32, +em: U32) -> Maybe<&2, String>:
  +tm = total_months_date(ey, em)
  +prev_tm = U32.sub(tm, 1)
  +prev_y = U32.div(prev_tm, 12)
  +prev_mo = U32.add(U32.mod(prev_tm, 12), 1)
  +dim = days_in_month_y(prev_y, prev_mo)
  +rem_ns = Bool.pick(U32, U32.is_eq(nanos, 0), 0, U32.sub(1000000000, nanos))
  +rem_secs = Bool.pick(U32, U32.is_eq(nanos, 0), U32.sub(86400, secs), U32.sub(86399, secs))
  Some{duration_format_parts(dneg, U32.sub(mos, 1), U32.sub(dim, 1), rem_secs, rem_ns)}

def duration_between_ldt_borrow_month(+dneg: Bool, +mos: U32, +secs: U32, +nanos: U32, +ey: U32, +em: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(mos, 0),
    Some{duration_format_parts(Bool.not(dneg), 0, 0, secs, nanos)},
    duration_between_ldt_borrow_month1(dneg, mos, secs, nanos, ey, em))

def duration_between_ldt_borrow_md(+dneg: Bool, +mos: U32, +dys: U32, +secs: U32, +nanos: U32, +ey: U32, +em: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(dys, 0),
    duration_between_ldt_borrow_month(dneg, mos, secs, nanos, ey, em),
    duration_between_ldt_borrow_day_md(dneg, mos, dys, secs, nanos))

def duration_between_ldt_normalize_md(+dneg: Bool, +mos: U32, +dys: U32, +tneg: Bool, +secs: U32, +nanos: U32, +ey: U32, +em: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(mos,0), Bool.and(U32.is_eq(dys,0), Bool.and(U32.is_eq(secs,0), U32.is_eq(nanos,0)))),
    Some{duration_format_parts(False{}, 0, 0, 0, 0)},
  Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(secs,0), U32.is_eq(nanos,0)),
    Some{duration_format_parts(dneg, mos, dys, 0, 0)},
  Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(mos,0), Bool.and(U32.is_eq(dys,0), True{})),
    Some{duration_format_parts(tneg, 0, 0, secs, nanos)},
  Bool.pick(Maybe<&2, String>, Bool.not(Bool.xor(dneg, tneg)),
    Some{duration_format_parts(dneg, mos, dys, secs, nanos)},
    duration_between_ldt_borrow_md(dneg, mos, dys, secs, nanos, ey, em)))))

def utc_ldt_from_secs_dp(dp: DateParts, +secs: U32, +nanos: U32) -> String:
  match dp:
    case date_parts{y, mo, da}:
      String.append(format_date(y, mo, da), String.append("T", format_time_parts(secs, nanos)))

def utc_ldt_from_secs(+z: U32, +secs: U32, +nanos: U32) -> String:
  utc_ldt_from_secs_dp(civil_from_days(z), secs, nanos)

def utc_ldt_adjust_pos(+z: U32, +local_secs: U32, +nanos: U32, +off_secs: U32) -> String:
  Bool.pick(String, Bool.not(u32_lt(local_secs, off_secs)),
    utc_ldt_from_secs(z, U32.sub(local_secs, off_secs), nanos),
    utc_ldt_from_secs(U32.sub(z, 1), U32.sub(U32.add(local_secs, 86400), off_secs), nanos))

def utc_ldt_adjust_neg(+z: U32, +local_secs: U32, +nanos: U32, +off_secs: U32) -> String:
  +s = U32.add(local_secs, off_secs)
  Bool.pick(String, u32_lt(s, 86400),
    utc_ldt_from_secs(z, s, nanos),
    utc_ldt_from_secs(U32.add(z, 1), U32.sub(s, 86400), nanos))

def datetime_to_utc_ldt_parts_tz(+y: U32, +mo: U32, +da: U32, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +neg: Bool, +off_secs: U32) -> String:
  +z = days_since_civil(y, mo, da)
  +local_secs = time_total_secs(h, mi, sec)
  Bool.pick(String, neg,
    utc_ldt_adjust_neg(z, local_secs, nanos, off_secs),
    utc_ldt_adjust_pos(z, local_secs, nanos, off_secs))

def datetime_to_utc_ldt_parts_off(+y: U32, +mo: U32, +da: U32, +h: U32, +mi: U32, +sec: U32, +nanos: U32, off: TzOffset) -> String:
  match off:
    case tz_off{neg, off_secs}:
      datetime_to_utc_ldt_parts_tz(y, mo, da, h, mi, sec, nanos, neg, off_secs)

def datetime_to_utc_ldt_parts(+y: U32, +mo: U32, +da: U32, +h: U32, +mi: U32, +sec: U32, +nanos: U32, +tz_str: String) -> String:
  +tz = Bool.pick(String, String.eq(tz_str, ""), "Z", tz_str)
  datetime_to_utc_ldt_parts_off(y, mo, da, h, mi, sec, nanos, tz_off_secs(tz))

def datetime_to_utc_ldt_time_parsed(+y: U32, +mo: U32, +da: U32, +time_str: String, +tz_str: String, tp: Maybe<&2, TimeParts>) -> String:
  match tp:
    case None{}:
      String.append(format_date(y, mo, da), String.append("T", time_str))
    case Some{time_parts{h, mi, sec, nanos}}:
      datetime_to_utc_ldt_parts(y, mo, da, h, mi, sec, nanos, tz_str)

def datetime_to_utc_ldt_time(+y: U32, +mo: U32, +da: U32, +time_str: String, +tz_str: String) -> String:
  datetime_to_utc_ldt_time_parsed(y, mo, da, time_str, tz_str, parse_time_string(time_str))

def datetime_to_utc_ldt_date_tz(+y: U32, +mo: U32, +da: U32, tpz: Pair(String, String)) -> String:
  match tpz:
    case (time_str, tz_str):
      datetime_to_utc_ldt_time(y, mo, da, time_str, tz_str)

def datetime_to_utc_ldt_date(+y: U32, +mo: U32, +da: U32, +t: String) -> String:
  datetime_to_utc_ldt_date_tz(y, mo, da, split_time_tz(t))

def datetime_to_utc_ldt_split_dp(+d: String, +t: String, dp: Maybe<&2, DateParts>) -> String:
  match dp:
    case None{}:
      String.append(String.append(d, "T"), t)
    case Some{date_parts{y, mo, da}}:
      datetime_to_utc_ldt_date(y, mo, da, t)

def datetime_to_utc_ldt_split(+d: String, +t: String) -> String:
  datetime_to_utc_ldt_split_dp(d, t, parse_date_string(d))

def datetime_to_utc_ldt_text_p(+text: String, p: Maybe<&2, StrPair>) -> String:
  match p:
    case None{}:
      text
    case Some{sp{d, t}}:
      datetime_to_utc_ldt_split(d, t)

def datetime_to_utc_ldt_text(+text: String) -> String:
  datetime_to_utc_ldt_text_p(text, split_once_char(text, 'T'))


def duration_between_dates_diff_md(p: Pair(Bool, Pair(U32, U32))) -> Maybe<&2, String>:
  match p:
    case (neg, md):
      match md:
        case (mos, dys):
          Some{duration_format_parts(neg, mos, dys, 0, 0)}

def duration_between_dates_apply(+dp1: DateParts, +dp2: DateParts) -> Maybe<&2, String>:
  match dp1:
    case date_parts{y1, m1, d1}:
      match dp2:
        case date_parts{y2, m2, d2}:
          duration_between_dates_diff_md(months_days_diff(y1, m1, d1, y2, m2, d2))

def duration_between_dates_dp2(+dp1: DateParts, +p2: Maybe<&2, DateParts>) -> Maybe<&2, String>:
  match p2:
    case None{}: None{}
    case Some{dp2}: duration_between_dates_apply(dp1, dp2)

def duration_between_dates_dp(+p1: Maybe<&2, DateParts>, +d2: String) -> Maybe<&2, String>:
  match p1:
    case None{}: None{}
    case Some{dp1}: duration_between_dates_dp2(dp1, parse_date_string(d2))

def duration_between_dates(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_dates_dp(parse_date_string(d1), d2)

# between localtime/time: seconds/nanos diff, no days component beyond 0? Cypher gives PT...
def secs_nanos_diff_same_sec(+ns1: U32, +ns2: U32) -> Pair(Bool, Pair(U32, U32)):
  Bool.pick(Pair(Bool, Pair(U32, U32)), u32_gte(ns2, ns1),
    (False{}, (0, U32.sub(ns2, ns1))),
    (True{}, (0, U32.sub(ns1, ns2))))

def secs_nanos_diff_neg(+s1: U32, +ns1: U32, +s2: U32, +ns2: U32) -> Pair(Bool, Pair(U32, U32)):
  Bool.pick(Pair(Bool, Pair(U32, U32)), u32_gte(ns1, ns2),
    (True{}, (U32.sub(s1, s2), U32.sub(ns1, ns2))),
    (True{}, (U32.sub(U32.sub(s1, s2), 1), U32.sub(U32.add(ns1, 1000000000), ns2))))

def secs_nanos_diff_pos(+s1: U32, +ns1: U32, +s2: U32, +ns2: U32) -> Pair(Bool, Pair(U32, U32)):
  Bool.pick(Pair(Bool, Pair(U32, U32)), u32_gte(ns2, ns1),
    (False{}, (U32.sub(s2, s1), U32.sub(ns2, ns1))),
    (False{}, (U32.sub(U32.sub(s2, s1), 1), U32.sub(U32.add(ns2, 1000000000), ns1))))

def secs_nanos_diff(+s1: U32, +ns1: U32, +s2: U32, +ns2: U32) -> Pair(Bool, Pair(U32, U32)):
  Bool.pick(Pair(Bool, Pair(U32, U32)), u32_gt(s2, s1),
    secs_nanos_diff_pos(s1, ns1, s2, ns2),
    Bool.pick(Pair(Bool, Pair(U32, U32)), u32_gt(s1, s2),
      secs_nanos_diff_neg(s1, ns1, s2, ns2),
      secs_nanos_diff_same_sec(ns1, ns2)))

def duration_between_times_diff(p: Pair(Bool, Pair(U32, U32))) -> Maybe<&2, String>:
  match p:
    case (neg, rest):
      match rest:
        case (secs, nanos):
          Some{duration_format_parts(neg, 0, 0, secs, nanos)}

def duration_between_times_apply(+tp1: TimeParts, +tp2: TimeParts) -> Maybe<&2, String>:
  match tp1:
    case time_parts{h1, m1, s1, ns1}:
      match tp2:
        case time_parts{h2, m2, s2, ns2}:
          duration_between_times_diff(secs_nanos_diff(time_total_secs(h1, m1, s1), ns1, time_total_secs(h2, m2, s2), ns2))

def duration_between_times_tp2(+tp1: TimeParts, +p2: Maybe<&2, TimeParts>) -> Maybe<&2, String>:
  match p2:
    case None{}: None{}
    case Some{tp2}: duration_between_times_apply(tp1, tp2)

def duration_between_times_tp(+p1: Maybe<&2, TimeParts>, +t2: String) -> Maybe<&2, String>:
  match p1:
    case None{}: None{}
    case Some{tp1}: duration_between_times_tp2(tp1, parse_time_string(t2))

def duration_between_times(+t1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times_tp(parse_time_string(t1), t2)

def duration_between_ldt_borrow(+dneg: Bool, +ddays: U32, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  +rem_ns = Bool.pick(U32, U32.is_eq(nanos, 0), 0, U32.sub(1000000000, nanos))
  +rem_secs = Bool.pick(U32, U32.is_eq(nanos, 0), U32.sub(86400, secs), U32.sub(86399, secs))
  +rem_days = U32.sub(ddays, 1)
  Some{duration_format_parts(dneg, 0, rem_days, rem_secs, rem_ns)}

def duration_between_ldt_normalize(+dneg: Bool, +ddays: U32, +tneg: Bool, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(ddays,0), U32.is_eq(secs,0)),
    Some{duration_format_parts(False{}, 0, 0, 0, nanos)},
  Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(secs,0), U32.is_eq(nanos,0)),
    Some{duration_format_parts(dneg, 0, ddays, 0, 0)},
  Bool.pick(Maybe<&2, String>, U32.is_eq(ddays,0),
    Some{duration_format_parts(tneg, 0, 0, secs, nanos)},
  Bool.pick(Maybe<&2, String>, Bool.not(Bool.xor(dneg, tneg)),
    Some{duration_format_parts(dneg, 0, ddays, secs, nanos)},
    duration_between_ldt_borrow(dneg, ddays, secs, nanos)))))

def duration_between_ldt_combine(+dneg: Bool, +ddays: U32, tdiff: Pair(Bool, Pair(U32, U32))) -> Maybe<&2, String>:
  match tdiff:
    case (tneg, rest):
      match rest:
        case (secs, nanos):
          duration_between_ldt_normalize(dneg, ddays, tneg, secs, nanos)

def duration_between_ldt_combine_md(+dneg: Bool, +mos: U32, +dys: U32, tdiff: Pair(Bool, Pair(U32, U32)), +ey: U32, +em: U32) -> Maybe<&2, String>:
  match tdiff:
    case (tneg, rest):
      match rest:
        case (secs, nanos):
          duration_between_ldt_normalize_md(dneg, mos, dys, tneg, secs, nanos, ey, em)

def duration_between_ldt_day_end(+dneg: Bool, +mos: U32, +dys: U32, +ts1: U32, +ns1: U32, +ts2: U32, +ns2: U32, +y1: U32, +mo1: U32, +y2: U32, +mo2: U32) -> Maybe<&2, String>:
  match dneg:
    case True{}:
      duration_between_ldt_combine_md(dneg, mos, dys, secs_nanos_diff(ts1, ns1, ts2, ns2), y1, mo1)
    case False{}:
      duration_between_ldt_combine_md(dneg, mos, dys, secs_nanos_diff(ts1, ns1, ts2, ns2), y2, mo2)

def duration_between_ldt_day(day_diff: Pair(Bool, Pair(U32, U32)), +ts1: U32, +ns1: U32, +ts2: U32, +ns2: U32, +y1: U32, +mo1: U32, +y2: U32, +mo2: U32) -> Maybe<&2, String>:
  match day_diff:
    case (dneg, md):
      match md:
        case (mos, dys):
          duration_between_ldt_day_end(dneg, mos, dys, ts1, ns1, ts2, ns2, y1, mo1, y2, mo2)

def duration_between_ldt_calc(+y1: U32, +mo1: U32, +da1: U32, +h1: U32, +mi1: U32, +s1: U32, +ns1: U32, +y2: U32, +mo2: U32, +da2: U32, +h2: U32, +mi2: U32, +s2: U32, +ns2: U32) -> Maybe<&2, String>:
  duration_between_ldt_day(months_days_diff(y1, mo1, da1, y2, mo2, da2), time_total_secs(h1, mi1, s1), ns1, time_total_secs(h2, mi2, s2), ns2, y1, mo1, y2, mo2)

def duration_between_ldt_apply(+d1p: DateParts, +t1p: TimeParts, +d2p: DateParts, +t2p: TimeParts) -> Maybe<&2, String>:
  match d1p:
    case date_parts{y1, mo1, da1}:
      match t1p:
        case time_parts{h1, mi1, s1, ns1}:
          match d2p:
            case date_parts{y2, mo2, da2}:
              match t2p:
                case time_parts{h2, mi2, s2, ns2}:
                  duration_between_ldt_calc(y1, mo1, da1, h1, mi1, s1, ns1, y2, mo2, da2, h2, mi2, s2, ns2)

def duration_between_ldt_parts(+dp1: Maybe<&2, DateParts>, +tp1: Maybe<&2, TimeParts>, +dp2: Maybe<&2, DateParts>, +tp2: Maybe<&2, TimeParts>) -> Maybe<&2, String>:
  match dp1:
    case None{}: None{}
    case Some{d1p}:
      match tp1:
        case None{}: None{}
        case Some{t1p}:
          match dp2:
            case None{}: None{}
            case Some{d2p}:
              match tp2:
                case None{}: None{}
                case Some{t2p}: duration_between_ldt_apply(d1p, t1p, d2p, t2p)

def duration_between_ldt_split2(+d1: String, +t1: String, +p2: Maybe<&2, StrPair>) -> Maybe<&2, String>:
  match p2:
    case None{}: None{}
    case Some{sp{d2,t2}}: duration_between_ldt_parts(parse_date_string(d1), parse_time_string(t1), parse_date_string(d2), parse_time_string(t2))

def duration_between_ldt_split(+p1: Maybe<&2, StrPair>, +b: String) -> Maybe<&2, String>:
  match p1:
    case None{}: None{}
    case Some{sp{d1,t1}}: duration_between_ldt_split2(d1, t1, split_once_char(b, 'T'))

def duration_between_localdatetimes(+a: String, +b: String) -> Maybe<&2, String>:
  duration_between_ldt_split(split_once_char(a, 'T'), b)

# cross-type duration.between helpers
def temporal_date_of_pick(+v: String, p: Maybe<&2, StrPair>) -> String:
  match p:
    case None{}: v
    case Some{sp{d, _}}: d

def temporal_date_of(+v: String) -> String:
  temporal_date_of_pick(v, split_once_char(v, 'T'))

def temporal_time_of_pick(+v: String, p: Maybe<&2, StrPair>) -> String:
  match p:
    case None{}:
      Bool.pick(String, String.contains(v, ":"),
        v,
        "00:00:00")
    case Some{sp{_, t}}: t

def temporal_time_of(+v: String) -> String:
  temporal_time_of_pick(v, split_once_char(v, 'T'))

def strip_tz_suffix_go(+text: String, +out: String, +idx: U32) -> String:
  match text:
    case SNil{}:
      out
    case SCon{c, rest}:
      Bool.pick(String, U32.is_eq(Char.to_u32(c), Char.to_u32('Z')),
        out,
        Bool.pick(String, U32.is_eq(Char.to_u32(c), Char.to_u32('[')),
          out,
          Bool.pick(String, Bool.and(u32_gt(idx, 0), Bool.or(U32.is_eq(Char.to_u32(c), Char.to_u32('+')), U32.is_eq(Char.to_u32(c), Char.to_u32('-')))),
            out,
            strip_tz_suffix_go(rest, String.append(out, SCon{c, SNil{}}), U32.add(idx, 1)))))

def strip_tz_suffix(+v: String) -> String:
  strip_tz_suffix_go(v, "", 0)

def temporal_localdatetime_of_pick(+v: String, p: Maybe<&2, StrPair>) -> String:
  match p:
    case None{}: v
    case Some{sp{d, t}}: String.append(String.append(d, "T"), strip_tz_suffix(t))

def temporal_localdatetime_of(+v: String) -> String:
  temporal_localdatetime_of_pick(v, split_once_char(v, 'T'))

def temporal_time_local(+v: String) -> String:
  strip_tz_suffix(temporal_time_of(v))

# UTC-normalized temporal helpers for tz-aware cross-type comparisons
def time_utc_secs_nanos_pos_ge(+local_secs: U32, +nanos: U32, +off_secs: U32, ge: Bool) -> Pair(U32, U32):
  match ge:
    case True{}:
      (U32.sub(local_secs, off_secs), nanos)
    case False{}:
      (U32.sub(U32.add(local_secs, 86400), off_secs), nanos)

def time_utc_secs_nanos_pos(+local_secs: U32, +nanos: U32, +off_secs: U32) -> Pair(U32, U32):
  time_utc_secs_nanos_pos_ge(local_secs, nanos, off_secs, Bool.not(u32_lt(local_secs, off_secs)))

def time_utc_secs_nanos_off(+local_secs: U32, +nanos: U32, off: TzOffset) -> Pair(U32, U32):
  match off:
    case tz_off{neg, off_secs}:
      match neg:
        case True{}:
          (U32.mod(U32.add(local_secs, off_secs), 86400), nanos)
        case False{}:
          time_utc_secs_nanos_pos(local_secs, nanos, off_secs)

def time_utc_secs_nanos_tp(+tp: TimeParts, +tz: String) -> Pair(U32, U32):
  match tp:
    case time_parts{h, m, sec, nanos}:
      time_utc_secs_nanos_off(time_total_secs(h, m, sec), nanos, tz_off_secs(Bool.pick(String, String.eq(tz, ""), "Z", tz)))

def time_utc_secs_nanos_tz(+tp: TimeParts, p: Pair(String, String)) -> Pair(U32, U32):
  match p:
    case (_, +tz):
      time_utc_secs_nanos_tp(tp, tz)

def time_utc_secs_nanos_parsed(tp: Maybe<&2, TimeParts>, +t: String) -> Pair(U32, U32):
  match tp:
    case None{}: (0, 0)
    case Some{tpv}: time_utc_secs_nanos_tz(tpv, split_time_tz(t))

def time_utc_secs_nanos(+t: String) -> Pair(U32, U32):
  time_utc_secs_nanos_parsed(parse_time_string(t), t)

def temporal_time_utc_fmt(sn: Pair(U32, U32)) -> String:
  match sn:
    case (secs, nanos): format_time_parts(secs, nanos)

def temporal_time_utc(+v: String) -> String:
  temporal_time_utc_fmt(time_utc_secs_nanos(v))

def temporal_datetime_utc_or_local(+v: String) -> String:
  datetime_to_utc_ldt_text(v)

# Both operands tz-aware: compare UTC
def duration_between_tzaware_times(+t1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_utc(t1), temporal_time_utc(t2))

def duration_between_tzaware_time_datetime(+t1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_utc(t1), temporal_time_utc(temporal_time_of(d2)))

def duration_between_tzaware_datetime_time(+d1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_utc(temporal_time_of(d1)), temporal_time_utc(t2))

def duration_between_tzaware_datetime_datetime(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_localdatetimes(datetime_to_utc_ldt_text(d1), datetime_to_utc_ldt_text(d2))

# Mixed tz-aware / non-tz-aware: compare local
def duration_between_date_localdatetime(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_localdatetimes(String.append(d1, "T00:00:00"), d2)

def duration_between_localdatetime_date(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_localdatetimes(d1, String.append(d2, "T00:00:00"))

def duration_between_date_time(+d1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times("00:00:00", temporal_time_local(t2))

def duration_between_time_date(+t1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(t1), "00:00:00")

def duration_between_localtime_localdatetime(+t1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_times(t1, temporal_time_local(d2))

def duration_between_localdatetime_localtime(+d1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(d1), t2)

def duration_between_localtime_datetime(+t1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_times(t1, temporal_time_local(d2))

def duration_between_datetime_localtime(+d1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(d1), t2)

def duration_between_time_localdatetime(+t1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(t1), temporal_time_local(d2))

def duration_between_localdatetime_time(+d1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(d1), temporal_time_local(t2))

def duration_between_date_localtime(+d1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times("00:00:00", t2)

def duration_between_localtime_date(+t1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_times(t1, "00:00:00")

def duration_between_date_datetime(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_localdatetimes(String.append(d1, "T00:00:00"), temporal_localdatetime_of(d2))

def duration_between_datetime_date(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_localdatetimes(temporal_localdatetime_of(d1), String.append(d2, "T00:00:00"))

def duration_between_datetime_localdatetime(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_localdatetimes(temporal_localdatetime_of(d1), d2)

def duration_between_localdatetime_datetime(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_localdatetimes(d1, temporal_localdatetime_of(d2))

def duration_between_time_localtime(+t1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(t1), t2)

def duration_between_localtime_time(+t1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(t1, temporal_time_local(t2))

def duration_between_time_datetime(+t1: String, +d2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(t1), temporal_time_local(d2))

def duration_between_datetime_time(+d1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(temporal_time_local(d1), temporal_time_local(t2))

def duration_between_time_time(+t1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_tzaware_times(t1, t2)

# cross-type dispatch for duration.between
def duration_between(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  match a b:
    case A.cypher_date{d1} A.cypher_date{d2}:
      duration_between_dates(d1, d2)
    case A.cypher_date{d1} A.cypher_local_time{t2}:
      duration_between_date_localtime(d1, t2)
    case A.cypher_date{d1} A.cypher_time{t2}:
      duration_between_date_time(d1, t2)
    case A.cypher_date{d1} A.cypher_local_datetime{d2}:
      duration_between_date_localdatetime(d1, d2)
    case A.cypher_date{d1} A.cypher_datetime{d2}:
      duration_between_date_datetime(d1, d2)
    case A.cypher_local_time{t1} A.cypher_date{d2}:
      duration_between_localtime_date(t1, d2)
    case A.cypher_local_time{t1} A.cypher_local_time{t2}:
      duration_between_times(t1, t2)
    case A.cypher_local_time{t1} A.cypher_time{t2}:
      duration_between_localtime_time(t1, t2)
    case A.cypher_local_time{t1} A.cypher_local_datetime{d2}:
      duration_between_localtime_localdatetime(t1, d2)
    case A.cypher_local_time{t1} A.cypher_datetime{d2}:
      duration_between_localtime_datetime(t1, d2)
    case A.cypher_time{t1} A.cypher_date{d2}:
      duration_between_time_date(t1, d2)
    case A.cypher_time{t1} A.cypher_local_time{t2}:
      duration_between_time_localtime(t1, t2)
    case A.cypher_time{t1} A.cypher_time{t2}:
      duration_between_tzaware_times(t1, t2)
    case A.cypher_time{t1} A.cypher_local_datetime{d2}:
      duration_between_time_localdatetime(t1, d2)
    case A.cypher_time{t1} A.cypher_datetime{d2}:
      duration_between_tzaware_time_datetime(t1, d2)
    case A.cypher_local_datetime{d1} A.cypher_date{d2}:
      duration_between_localdatetime_date(d1, d2)
    case A.cypher_local_datetime{d1} A.cypher_local_time{t2}:
      duration_between_localdatetime_localtime(d1, t2)
    case A.cypher_local_datetime{d1} A.cypher_time{t2}:
      duration_between_localdatetime_time(d1, t2)
    case A.cypher_local_datetime{d1} A.cypher_local_datetime{d2}:
      duration_between_localdatetimes(d1, d2)
    case A.cypher_local_datetime{d1} A.cypher_datetime{d2}:
      duration_between_localdatetime_datetime(d1, d2)
    case A.cypher_datetime{d1} A.cypher_date{d2}:
      duration_between_datetime_date(d1, d2)
    case A.cypher_datetime{d1} A.cypher_local_time{t2}:
      duration_between_datetime_localtime(d1, t2)
    case A.cypher_datetime{d1} A.cypher_time{t2}:
      duration_between_tzaware_datetime_time(d1, t2)
    case A.cypher_datetime{d1} A.cypher_local_datetime{d2}:
      duration_between_datetime_localdatetime(d1, d2)
    case A.cypher_datetime{d1} A.cypher_datetime{d2}:
      duration_between_tzaware_datetime_datetime(d1, d2)
    case _ _:
      None{}

# duration.inMonths/inDays/inSeconds
def total_months(+y: U32, +m: U32) -> U32:
  U32.add(U32.mul(y, 12), U32.sub(m, 1))

def months_diff(+y1: U32, +m1: U32, +y2: U32, +m2: U32) -> Pair(Bool, U32):
  +a = total_months(y1, m1)
  +b = total_months(y2, m2)
  Bool.pick(Pair(Bool, U32), u32_gte(b, a), (False{}, U32.sub(b, a)), (True{}, U32.sub(a, b)))

def duration_in_months_dates_md(p: Pair(Bool, Pair(U32, U32))) -> Maybe<&2, String>:
  match p:
    case (neg, md):
      match md:
        case (mo, _):
          Some{duration_format_parts(neg, mo, 0, 0, 0)}

def duration_in_months_dates_apply(+dp1: DateParts, +dp2: DateParts) -> Maybe<&2, String>:
  match dp1:
    case date_parts{y1, m1, d1}:
      match dp2:
        case date_parts{y2, m2, d2}:
          duration_in_months_dates_md(months_days_diff(y1, m1, d1, y2, m2, d2))

def duration_in_months_dates_dp2(+dp1: DateParts, +p2: Maybe<&2, DateParts>) -> Maybe<&2, String>:
  match p2:
    case None{}: None{}
    case Some{dp2}: duration_in_months_dates_apply(dp1, dp2)

def duration_in_months_dates_dp(+p1: Maybe<&2, DateParts>, +d2: String) -> Maybe<&2, String>:
  match p1:
    case None{}: None{}
    case Some{dp1}: duration_in_months_dates_dp2(dp1, parse_date_string(d2))

def duration_in_months_dates(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_in_months_dates_dp(parse_date_string(d1), d2)

def duration_in_days_dates_diff(p: Pair(Bool, U32)) -> Maybe<&2, String>:
  match p:
    case (neg, days):
      Some{duration_format_parts(neg, 0, days, 0, 0)}

def duration_in_days_dates_apply(+dp1: DateParts, +dp2: DateParts) -> Maybe<&2, String>:
  match dp1:
    case date_parts{y1, m1, d1}:
      match dp2:
        case date_parts{y2, m2, d2}:
          duration_in_days_dates_diff(civil_days_diff(y1, m1, d1, y2, m2, d2))

def duration_in_days_dates_dp2(+dp1: DateParts, +p2: Maybe<&2, DateParts>) -> Maybe<&2, String>:
  match p2:
    case None{}: None{}
    case Some{dp2}: duration_in_days_dates_apply(dp1, dp2)

def duration_in_days_dates_dp(+p1: Maybe<&2, DateParts>, +d2: String) -> Maybe<&2, String>:
  match p1:
    case None{}: None{}
    case Some{dp1}: duration_in_days_dates_dp2(dp1, parse_date_string(d2))

def duration_in_days_dates(+d1: String, +d2: String) -> Maybe<&2, String>:
  duration_in_days_dates_dp(parse_date_string(d1), d2)

def duration_in_seconds_times(+t1: String, +t2: String) -> Maybe<&2, String>:
  duration_between_times(t1, t2)

def duration_in_seconds_ldt_borrow_days(+dneg: Bool, +day_secs: U32, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(nanos, 0),
    Some{duration_format_parts(dneg, 0, 0, U32.sub(day_secs, secs), 0)},
    Some{duration_format_parts(dneg, 0, 0, U32.sub(U32.sub(day_secs, secs), 1), U32.sub(1000000000, nanos))})

def duration_in_seconds_ldt_borrow_time(+dneg: Bool, +day_secs: U32, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, U32.is_eq(nanos, 0),
    Some{duration_format_parts(Bool.not(dneg), 0, 0, U32.sub(secs, day_secs), 0)},
    Some{duration_format_parts(Bool.not(dneg), 0, 0, U32.sub(secs, day_secs), nanos)})

def duration_in_seconds_ldt_borrow(+dneg: Bool, +day_secs: U32, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, u32_gt(day_secs, secs),
    duration_in_seconds_ldt_borrow_days(dneg, day_secs, secs, nanos),
    Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(day_secs, secs), U32.is_eq(nanos, 0)),
      Some{duration_format_parts(False{}, 0, 0, 0, 0)},
      duration_in_seconds_ldt_borrow_time(dneg, day_secs, secs, nanos)))

def duration_in_seconds_ldt_norm(+dneg: Bool, +ddays: U32, +tneg: Bool, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  +day_secs = U32.mul(ddays, 86400)
  Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(ddays,0), Bool.and(U32.is_eq(secs,0), U32.is_eq(nanos,0))),
    Some{duration_format_parts(False{}, 0, 0, 0, 0)},
  Bool.pick(Maybe<&2, String>, U32.is_eq(ddays,0),
    Some{duration_format_parts(tneg, 0, 0, secs, nanos)},
  Bool.pick(Maybe<&2, String>, Bool.and(U32.is_eq(secs,0), U32.is_eq(nanos,0)),
    Some{duration_format_parts(dneg, 0, 0, day_secs, 0)},
  Bool.pick(Maybe<&2, String>, Bool.not(Bool.xor(dneg, tneg)),
    Some{duration_format_parts(dneg, 0, 0, U32.add(day_secs, secs), nanos)},
    duration_in_seconds_ldt_borrow(dneg, day_secs, secs, nanos)))))

def duration_in_seconds_ldt_combine(+dneg: Bool, +ddays: U32, tdiff: Pair(Bool, Pair(U32, U32))) -> Maybe<&2, String>:
  match tdiff:
    case (tneg, rest):
      match rest:
        case (secs, nanos):
          duration_in_seconds_ldt_norm(dneg, ddays, tneg, secs, nanos)

def duration_in_seconds_ldt_day(day_diff: Pair(Bool, U32), +ts1: U32, +ns1: U32, +ts2: U32, +ns2: U32) -> Maybe<&2, String>:
  match day_diff:
    case (dneg, ddays):
      duration_in_seconds_ldt_combine(dneg, ddays, secs_nanos_diff(ts1, ns1, ts2, ns2))

def duration_in_seconds_ldt_calc(+y1: U32, +mo1: U32, +da1: U32, +h1: U32, +mi1: U32, +s1: U32, +ns1: U32, +y2: U32, +mo2: U32, +da2: U32, +h2: U32, +mi2: U32, +s2: U32, +ns2: U32) -> Maybe<&2, String>:
  duration_in_seconds_ldt_day(civil_days_diff(y1, mo1, da1, y2, mo2, da2), time_total_secs(h1, mi1, s1), ns1, time_total_secs(h2, mi2, s2), ns2)

def duration_in_seconds_ldt_apply(+d1p: DateParts, +t1p: TimeParts, +d2p: DateParts, +t2p: TimeParts) -> Maybe<&2, String>:
  match d1p:
    case date_parts{y1, mo1, da1}:
      match t1p:
        case time_parts{h1, mi1, s1, ns1}:
          match d2p:
            case date_parts{y2, mo2, da2}:
              match t2p:
                case time_parts{h2, mi2, s2, ns2}:
                  duration_in_seconds_ldt_calc(y1, mo1, da1, h1, mi1, s1, ns1, y2, mo2, da2, h2, mi2, s2, ns2)

def duration_in_seconds_ldt_parts(+dp1: Maybe<&2, DateParts>, +tp1: Maybe<&2, TimeParts>, +dp2: Maybe<&2, DateParts>, +tp2: Maybe<&2, TimeParts>) -> Maybe<&2, String>:
  match dp1:
    case None{}: None{}
    case Some{d1p}:
      match tp1:
        case None{}: None{}
        case Some{t1p}:
          match dp2:
            case None{}: None{}
            case Some{d2p}:
              match tp2:
                case None{}: None{}
                case Some{t2p}: duration_in_seconds_ldt_apply(d1p, t1p, d2p, t2p)

def duration_in_seconds_ldt_split2(+d1: String, +t1: String, +p2: Maybe<&2, StrPair>) -> Maybe<&2, String>:
  match p2:
    case None{}: None{}
    case Some{sp{d2,t2}}: duration_in_seconds_ldt_parts(parse_date_string(d1), parse_time_string(t1), parse_date_string(d2), parse_time_string(t2))

def duration_in_seconds_ldt_split(+p1: Maybe<&2, StrPair>, +b: String) -> Maybe<&2, String>:
  match p1:
    case None{}: None{}
    case Some{sp{d1,t1}}: duration_in_seconds_ldt_split2(d1, t1, split_once_char(b, 'T'))

def duration_in_seconds_localdatetimes(+a: String, +b: String) -> Maybe<&2, String>:
  duration_in_seconds_ldt_split(split_once_char(a, 'T'), b)


# --- truncate ----------------------------------------------------------------

def truncate_date_unit(+unit: String, +y: U32, +m: U32, +d: U32) -> DateParts:
  Bool.pick(DateParts, String.eq(unit, "millennium"),
    date_parts{U32.mul(U32.div(y, 1000), 1000), 1, 1},
  Bool.pick(DateParts, String.eq(unit, "century"),
    date_parts{U32.mul(U32.div(y, 100), 100), 1, 1},
  Bool.pick(DateParts, String.eq(unit, "decade"),
    date_parts{U32.mul(U32.div(y, 10), 10), 1, 1},
  Bool.pick(DateParts, String.eq(unit, "year"),
    date_parts{y, 1, 1},
  Bool.pick(DateParts, String.eq(unit, "weekyear"),
    date_parts{y, 1, 1},
  Bool.pick(DateParts, String.eq(unit, "quarter"),
    date_parts{y, U32.add(U32.mul(U32.div(U32.sub(m, 1), 3), 3), 1), 1},
  Bool.pick(DateParts, String.eq(unit, "month"),
    date_parts{y, m, 1},
  Bool.pick(DateParts, String.eq(unit, "week"),
    date_parts{y, m, d},
    date_parts{y, m, d}))))))))

def temporal_ldt_for_in_seconds_utc(+v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_date{d}: Some{String.append(d, "T00:00:00")}
    case A.cypher_local_datetime{d}: Some{d}
    case A.cypher_datetime{d}: Some{datetime_to_utc_ldt_text(d)}
    case _: None{}

def temporal_ldt_for_in_seconds_local(+v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_date{d}: Some{String.append(d, "T00:00:00")}
    case A.cypher_local_datetime{d}: Some{d}
    case A.cypher_datetime{d}: Some{temporal_localdatetime_of(d)}
    case _: None{}

# temporal value date/localdatetime extraction for inMonths/inDays
def is_tzaware_temporal(+v: A.CypherValue) -> Bool:
  match v:
    case A.cypher_time{_}: True{}
    case A.cypher_datetime{_}: True{}
    case _: False{}

def temporal_date_for_in_utc(+v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_date{d}: Some{d}
    case A.cypher_local_datetime{d}: Some{temporal_date_of(d)}
    case A.cypher_datetime{d}: Some{temporal_date_of(datetime_to_utc_ldt_text(d))}
    case _: None{}

def temporal_date_for_in_local(+v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_date{d}: Some{d}
    case A.cypher_local_datetime{d}: Some{temporal_date_of(d)}
    case A.cypher_datetime{d}: Some{temporal_date_of(d)}
    case _: None{}

def duration_in_months_no_date(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  match a b:
    case A.cypher_local_time{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_date{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_date{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_date{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_date{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_local_datetime{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_datetime{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_local_datetime{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_datetime{_}: Some{"PT0S"}
    case A.cypher_local_datetime{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_local_datetime{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_datetime{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_datetime{_} A.cypher_time{_}: Some{"PT0S"}
    case _ _: None{}

def duration_in_months_from_parts(p: Maybe<&2, DurationParts>) -> Maybe<&2, String>:
  match p:
    case None{}: None{}
    case Some{dur_parts{neg, months, _, _, _}}:
      Some{duration_format_parts(neg, months, 0, 0, 0)}

def duration_in_months_from_str(r: Maybe<&2, String>) -> Maybe<&2, String>:
  match r:
    case None{}: None{}
    case Some{s}: duration_in_months_from_parts(duration_parse(s))

def duration_in_months_ld2(+a: A.CypherValue, +b: A.CypherValue, +d1: String, ld2: Maybe<&2, String>) -> Maybe<&2, String>:
  match ld2:
    case Some{d2}:
      duration_in_months_from_str(duration_between_localdatetimes(d1, d2))
    case None{}:
      duration_in_months_no_date(a, b)

def duration_in_months_ld1(+a: A.CypherValue, +b: A.CypherValue, ld1: Maybe<&2, String>, b_utc: Bool) -> Maybe<&2, String>:
  match ld1:
    case Some{d1}:
      duration_in_months_ld2(a, b, d1, Bool.pick(Maybe<&2, String>, b_utc, temporal_ldt_for_in_seconds_utc(b), temporal_ldt_for_in_seconds_local(b)))
    case None{}:
      duration_in_months_no_date(a, b)

def duration_in_months(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  +both_tz = Bool.and(is_tzaware_temporal(a), is_tzaware_temporal(b))
  duration_in_months_ld1(a, b, Bool.pick(Maybe<&2, String>, both_tz, temporal_ldt_for_in_seconds_utc(a), temporal_ldt_for_in_seconds_local(a)), both_tz)

def temporal_ldt_for_in_seconds(+v: A.CypherValue) -> Maybe<&2, String>:
  temporal_ldt_for_in_seconds_utc(v)
def duration_in_days_no_date(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  match a b:
    case A.cypher_local_time{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_date{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_date{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_date{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_date{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_local_datetime{_}: Some{"PT0S"}
    case A.cypher_local_time{_} A.cypher_datetime{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_local_datetime{_}: Some{"PT0S"}
    case A.cypher_time{_} A.cypher_datetime{_}: Some{"PT0S"}
    case A.cypher_local_datetime{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_local_datetime{_} A.cypher_time{_}: Some{"PT0S"}
    case A.cypher_datetime{_} A.cypher_local_time{_}: Some{"PT0S"}
    case A.cypher_datetime{_} A.cypher_time{_}: Some{"PT0S"}
    case _ _: None{}


def duration_in_days_from_components(+neg: Bool, +months: U32, +days: U32, +secs: U32, +nanos: U32) -> Maybe<&2, String>:
  # for inSeconds result months==0, so total days = days + secs/86400
  +extra = U32.div(secs, 86400)
  +total = U32.add(days, extra)
  Bool.pick(Maybe<&2, String>, U32.is_eq(total, 0),
    Some{"PT0S"},
    Some{duration_format_parts(neg, 0, total, 0, 0)})
def duration_in_days_from_parts(p: Maybe<&2, DurationParts>) -> Maybe<&2, String>:
  match p:
    case None{}: None{}
    case Some{dur_parts{neg, months, days, secs, nanos}}:
      duration_in_days_from_components(neg, months, days, secs, nanos)
def duration_in_days_from_secs_str(+s: String) -> Maybe<&2, String>:
  # s is like PT...S, PnD, or PT0S; convert to total seconds then to days
  +p = duration_parse(s)
  duration_in_days_from_parts(p)
def duration_in_days_from_seconds(r: Maybe<&2, String>) -> Maybe<&2, String>:
  match r:
    case None{}: None{}
    case Some{s}:
      duration_in_days_from_secs_str(s)

def duration_in_days_ldt(+d1: String, +d2: String) -> Maybe<&2, String>:
  +r = duration_in_seconds_localdatetimes(d1, d2)
  duration_in_days_from_seconds(r)

def duration_in_days_ld2(+a: A.CypherValue, +b: A.CypherValue, +d1: String, ld2: Maybe<&2, String>) -> Maybe<&2, String>:
  match ld2:
    case Some{d2}:
      duration_in_days_ldt(d1, d2)
    case None{}:
      duration_in_days_no_date(a, b)

def duration_in_days_ld1(+a: A.CypherValue, +b: A.CypherValue, ld1: Maybe<&2, String>, b_utc: Bool) -> Maybe<&2, String>:
  match ld1:
    case Some{d1}:
      duration_in_days_ld2(a, b, d1, Bool.pick(Maybe<&2, String>, b_utc, temporal_ldt_for_in_seconds_utc(b), temporal_ldt_for_in_seconds_local(b)))
    case None{}:
      duration_in_days_no_date(a, b)

def duration_in_days(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  +both_tz = Bool.and(is_tzaware_temporal(a), is_tzaware_temporal(b))
  duration_in_days_ld1(a, b, Bool.pick(Maybe<&2, String>, both_tz, temporal_ldt_for_in_seconds_utc(a), temporal_ldt_for_in_seconds_local(a)), both_tz)


def temporal_time_local_for_in_seconds(+v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_local_time{t}: Some{t}
    case A.cypher_time{t}: Some{temporal_time_local(t)}
    case _: None{}

def temporal_time_utc_for_in_seconds(+v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_local_time{t}: Some{t}
    case A.cypher_time{t}: Some{temporal_time_utc(t)}
    case _: None{}

def duration_in_seconds_time_with_date_utc(+a: A.CypherValue, +b: A.CypherValue, +tt1: String) -> Maybe<&2, String>:
  match b:
    case A.cypher_date{_}: duration_in_seconds_times(tt1, "00:00:00")
    case A.cypher_local_datetime{d}: duration_in_seconds_times(tt1, temporal_time_local(d))
    case A.cypher_datetime{d}: duration_in_seconds_times(tt1, temporal_time_utc(temporal_time_of(d)))
    case _: None{}
def duration_in_seconds_date_with_time_utc(+a: A.CypherValue, +b: A.CypherValue, +tt2: String) -> Maybe<&2, String>:
  match a:
    case A.cypher_date{_}: duration_in_seconds_times("00:00:00", tt2)
    case A.cypher_local_datetime{d}: duration_in_seconds_times(temporal_time_local(d), tt2)
    case A.cypher_datetime{d}: duration_in_seconds_times(temporal_time_utc(temporal_time_of(d)), tt2)
    case _: None{}
def duration_in_seconds_time_with_date_local(+a: A.CypherValue, +b: A.CypherValue, +tt1: String) -> Maybe<&2, String>:
  match b:
    case A.cypher_date{_}: duration_in_seconds_times(tt1, "00:00:00")
    case A.cypher_local_datetime{d}: duration_in_seconds_times(tt1, temporal_time_local(d))
    case A.cypher_datetime{d}: duration_in_seconds_times(tt1, temporal_time_local(d))
    case _: None{}
def duration_in_seconds_date_with_time_local(+a: A.CypherValue, +b: A.CypherValue, +tt2: String) -> Maybe<&2, String>:
  match a:
    case A.cypher_date{_}: duration_in_seconds_times("00:00:00", tt2)
    case A.cypher_local_datetime{d}: duration_in_seconds_times(temporal_time_local(d), tt2)
    case A.cypher_datetime{d}: duration_in_seconds_times(temporal_time_local(d), tt2)
    case _: None{}

def duration_in_seconds_time_mix_utc_t2(+a: A.CypherValue, +b: A.CypherValue, +tt1: String, t2: Maybe<&2, String>) -> Maybe<&2, String>:
  match t2:
    case Some{tt2}:
      duration_in_seconds_times(tt1, tt2)
    case None{}:
      duration_in_seconds_time_with_date_utc(a, b, tt1)

def duration_in_seconds_time_mix_utc_no_t1(+a: A.CypherValue, +b: A.CypherValue, t2: Maybe<&2, String>) -> Maybe<&2, String>:
  match t2:
    case Some{tt2}:
      duration_in_seconds_date_with_time_utc(a, b, tt2)
    case None{}:
      None{}
def duration_in_seconds_time_mix_utc_t1(+a: A.CypherValue, +b: A.CypherValue, t1: Maybe<&2, String>) -> Maybe<&2, String>:
  match t1:
    case Some{tt1}:
      duration_in_seconds_time_mix_utc_t2(a, b, tt1, temporal_time_utc_for_in_seconds(b))
    case None{}:
      duration_in_seconds_time_mix_utc_no_t1(a, b, temporal_time_utc_for_in_seconds(b))


def duration_in_seconds_time_mix_utc(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  duration_in_seconds_time_mix_utc_t1(a, b, temporal_time_utc_for_in_seconds(a))

def duration_in_seconds_time_mix_local_t2(+a: A.CypherValue, +b: A.CypherValue, +tt1: String, t2: Maybe<&2, String>) -> Maybe<&2, String>:
  match t2:
    case Some{tt2}:
      duration_in_seconds_times(tt1, tt2)
    case None{}:
      duration_in_seconds_time_with_date_local(a, b, tt1)

def duration_in_seconds_time_mix_local_no_t1(+a: A.CypherValue, +b: A.CypherValue, t2: Maybe<&2, String>) -> Maybe<&2, String>:
  match t2:
    case Some{tt2}:
      duration_in_seconds_date_with_time_local(a, b, tt2)
    case None{}:
      None{}
def duration_in_seconds_time_mix_local_t1(+a: A.CypherValue, +b: A.CypherValue, t1: Maybe<&2, String>) -> Maybe<&2, String>:
  match t1:
    case Some{tt1}:
      duration_in_seconds_time_mix_local_t2(a, b, tt1, temporal_time_local_for_in_seconds(b))
    case None{}:
      duration_in_seconds_time_mix_local_no_t1(a, b, temporal_time_local_for_in_seconds(b))


def duration_in_seconds_time_mix_local(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  duration_in_seconds_time_mix_local_t1(a, b, temporal_time_local_for_in_seconds(a))

def duration_in_seconds_time_mix_pick(+a: A.CypherValue, +b: A.CypherValue, both: Bool) -> Maybe<&2, String>:
  match both:
    case True{}:
      duration_in_seconds_time_mix_utc(a, b)
    case False{}:
      duration_in_seconds_time_mix_local(a, b)

def duration_in_seconds_time_mix(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  duration_in_seconds_time_mix_pick(a, b, Bool.and(is_tzaware_temporal(a), is_tzaware_temporal(b)))



def duration_in_seconds_ld2(+a: A.CypherValue, +b: A.CypherValue, +d1: String, ld2: Maybe<&2, String>) -> Maybe<&2, String>:
  match ld2:
    case Some{d2}:
      duration_in_seconds_localdatetimes(d1, d2)
    case None{}:
      duration_in_seconds_time_mix(a, b)

def duration_in_seconds_ld1(+a: A.CypherValue, +b: A.CypherValue, ld1: Maybe<&2, String>, b_utc: Bool) -> Maybe<&2, String>:
  match ld1:
    case Some{d1}:
      duration_in_seconds_ld2(a, b, d1, Bool.pick(Maybe<&2, String>, b_utc, temporal_ldt_for_in_seconds_utc(b), temporal_ldt_for_in_seconds_local(b)))
    case None{}:
      duration_in_seconds_time_mix(a, b)

def duration_in_seconds(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, String>:
  +both_tz = Bool.and(is_tzaware_temporal(a), is_tzaware_temporal(b))
  duration_in_seconds_ld1(a, b, Bool.pick(Maybe<&2, String>, both_tz, temporal_ldt_for_in_seconds_utc(a), temporal_ldt_for_in_seconds_local(a)), both_tz)


def date_truncate_fmt(+dp: DateParts) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      Some{format_date(y, m, d)}

def date_truncate_apply(+unit: String, +dp: DateParts) -> Maybe<&2, String>:
  match dp:
    case date_parts{y, m, d}:
      date_truncate_fmt(truncate_date_unit(unit, y, m, d))

def date_truncate_dp(+unit: String, +p: Maybe<&2, DateParts>) -> Maybe<&2, String>:
  match p:
    case None{}: None{}
    case Some{dp}: date_truncate_apply(unit, dp)

def date_truncate(+unit: String, +date_text: String) -> Maybe<&2, String>:
  date_truncate_dp(String.to_lower(unit), parse_date_string(date_text))
