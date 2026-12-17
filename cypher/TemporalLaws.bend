import Base
import ./Ast.bend as A
import ./Temporal.bend as T
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Integer.bend as I

# Laws of Temporal.bend kept apart: Temporal.bend is imported by every query
# module, and a module's laws are checked with each file that imports it.

def text_of(m: Maybe<&2, String>) -> String:
  match m:
    case Some{s}:
      s
    case None{}:
      "?"

def shown(r: T.TResult) -> String:
  match r:
    case T.t_ok{v}:
      text_of(T.show_temporal(v))
    case T.t_err{m}:
      m
    case T.t_none{}:
      "none"

def text(name: String, s: String) -> String:
  shown(T.temporal_construct(name, [A.cypher_string{s}]))

law reads_and_shows_iso_text:
  {[
    text("date", "2015-W30-2"),
    text("date", "2015202"),
    text("time", "214032.142Z"),
    text("time", "2140-02"),
    text("datetime", "2015-W30T2140-00:00"),
    text("datetime", "1818-07-21T21:40:32.142[Europe/Stockholm]"),
    text("datetime", "2015-07-21T21:40:32.142[Europe/London]"),
    text("duration", "P0.75M"),
    text("duration", "P2012-02-02T14:37:21.545"),
    text("duration", "PT-0.4S"),
    text("localdatetime", "-999999999-01-01"),
  ] == [
    "2015-07-21", "2015-07-21", "21:40:32.142Z", "21:40-02:00", "2015-07-20T21:40Z",
    "1818-07-21T21:40:32.142+00:53:28[Europe/Stockholm]", "2015-07-21T21:40:32.142+01:00[Europe/London]",
    "P22DT19H51M49.5S", "P2012Y2M2DT14H37M21.545S", "PT-0.4S", "-999999999-01-01T00:00",
  ] : List<&2, String>}

def reads_and_shows_iso_text():
  {==}

law daylight_saving_in_stockholm:
  {[
    shown(T.temporal_construct("datetime", [A.cypher_map{[
      A.cypher_map_entry{"year", A.int(2017)}, A.cypher_map_entry{"month", A.int(10)},
      A.cypher_map_entry{"day", A.int(29)}, A.cypher_map_entry{"hour", A.int(0)},
      A.cypher_map_entry{"timezone", A.cypher_string{"Europe/Stockholm"}}]}])),
    shown(T.temporal_construct("datetime", [A.cypher_map{[
      A.cypher_map_entry{"year", A.int(2017)}, A.cypher_map_entry{"month", A.int(10)},
      A.cypher_map_entry{"day", A.int(29)}, A.cypher_map_entry{"hour", A.int(4)},
      A.cypher_map_entry{"timezone", A.cypher_string{"Europe/Stockholm"}}]}])),
  ] == ["2017-10-29T00:00+02:00[Europe/Stockholm]", "2017-10-29T04:00+01:00[Europe/Stockholm]"] : List<&2, String>}

def daylight_saving_in_stockholm():
  {==}

# --- Laws ------------------------------------------------------------------------

law calendar_roundtrip:
  {[
    T.days_from_civil(1970, 1, 1),
    T.days_from_civil(2015, 7, 21),
    T.days_from_civil(4294966297, 1, 1),
  ] == [W.W64{0, 0}, W.W64{0, 16637}, W.W64{4294967295, 4293882891}] : List<&2, W.W64>}

def calendar_roundtrip():
  {==}

law calendar_back:
  {[T.civil_from_days(W.W64{0, 16637}), T.civil_from_days(W.W64{4294967295, 4293882891}), T.date_of_week(1817, 1, 1), T.date_of_ordinal(1984, 202)]
   == [A.cypher_ymd{2015, 7, 21}, A.cypher_ymd{4294966297, 1, 1}, A.cypher_ymd{1816, 12, 30}, A.cypher_ymd{1984, 7, 20}] : List<&2, A.CypherDate>}

def calendar_back():
  {==}
