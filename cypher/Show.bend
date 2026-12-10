import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Integer.bend as I
import ./Temporal.bend as T

# Deterministic openCypher value formatting for conformance reports.

def show_string(value: String) -> String:
  "'" ++ value ++ "'"

def show_labels_go(labels: List<&2, String>, acc: String) -> String:
  match labels:
    case Nil{}:
      acc
    case label <> rest:
      show_labels_go(rest, acc ++ label)

def show_labels(labels: List<&2, String>) -> String:
  show_labels_go(labels, "")

def byte_values_go(
  bytes: List<&2, U32>,
  +acc: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match bytes:
    case Nil{}:
      List.reverse(&2, A.CypherValue, acc)
    case number <> rest:
      byte_values_go(rest, A.cypher_integer{number} <> acc)

type CypherShowMode is Data:
  show_value_mode{value: A.CypherValue}
  show_list_mode{values: List<&2, A.CypherValue>, first: Bool, acc: String}
  show_map_mode{entries: List<&2, A.CypherMapEntry>, first: Bool, acc: String}

def show_go(
  +fuel: Nat,
  value: A.CypherValue,
  mode: CypherShowMode
) -> String:
  match fuel:
    case 0n:
      "<fuel>"
    case 1n+next_fuel:
      match mode:
        case show_value_mode{current}:
          match current:
            case A.cypher_null{}:
              "null"
            case A.cypher_bool{flag}:
              match flag:
                case True{}:
                  "true"
                case False{}:
                  "false"
            case A.cypher_integer{number}:
              U32.show(number)
            case A.cypher_negative_integer{magnitude}:
              "-" ++ U32.show(magnitude)
            case A.cypher_wide_integer{_, _, _}:
              I.integer_show(current)
            case A.cypher_float{number}:
              FL.show(number)
            case A.cypher_string{text}:
              show_string(text)
            case A.cypher_bytes{+bytes}:
              +values = byte_values_go(bytes, Nil{})
              show_go(next_fuel, current, show_list_mode{values, True{}, "["})
            case A.cypher_date{_}:
              "DATE " ++ show_string(T.show_temporal_text(current))
            case A.cypher_time{_, _}:
              "TIME " ++ show_string(T.show_temporal_text(current))
            case A.cypher_local_time{_}:
              "LOCALTIME " ++ show_string(T.show_temporal_text(current))
            case A.cypher_local_datetime{_, _}:
              "LOCALDATETIME " ++ show_string(T.show_temporal_text(current))
            case A.cypher_datetime{_, _, _, _}:
              "DATETIME " ++ show_string(T.show_temporal_text(current))
            case A.cypher_duration{_}:
              "DURATION " ++ show_string(T.show_temporal_text(current))
            case A.cypher_point{text}:
              "POINT " ++ show_string(text)
            case A.cypher_list{+values}:
              show_go(next_fuel, current, show_list_mode{values, True{}, "["})
            case A.cypher_map{+entries}:
              show_go(next_fuel, current, show_map_mode{entries, True{}, "{"})
            case A.cypher_node{A.cypher_node_value{id, labels, _}}:
              "node(" ++ id ++ ":" ++ show_labels(labels) ++ ")"
            case A.cypher_relationship{A.cypher_relationship_value{id, kind, start, end, _}}:
              "relationship(" ++ id ++ ":" ++ kind ++ ":" ++ start ++ "->" ++ end ++ ")"
            case A.cypher_path{+values}:
              show_go(next_fuel, current, show_list_mode{values, True{}, "["})

        case show_list_mode{values, first, acc}:
          match values:
            case Nil{}:
              acc ++ "]"
            case +item <> rest:
              +prefix = Bool.pick(String, first, "", ", ")
              +rendered = show_go(next_fuel, item, show_value_mode{item})
              +next_acc = acc ++ prefix ++ rendered
              show_go(next_fuel, item, show_list_mode{rest, False{}, next_acc})

        case show_map_mode{entries, first, acc}:
          match entries:
            case Nil{}:
              acc ++ "}"
            case A.cypher_map_entry{key, +item} <> rest:
              +prefix = Bool.pick(String, first, "", ", ")
              +rendered = show_go(next_fuel, item, show_value_mode{item})
              +next_acc = acc ++ prefix ++ key ++ ": " ++ rendered
              show_go(next_fuel, item, show_map_mode{rest, False{}, next_acc})

def show_value(+value: A.CypherValue) -> String:
  show_go(4096n, value, show_value_mode{value})

def show_values(values: List<&2, A.CypherValue>) -> String:
  show_value(A.cypher_list{values})

# --- Laws --------------------------------------------------------------------

law shows_scalar_values:
  {[
    show_value(A.cypher_null{}),
    show_value(A.cypher_bool{True{}}),
    show_value(A.cypher_integer{42}),
    show_value(A.cypher_string{"Ada"}),
  ] == ["null", "true", "42", "'Ada'"] : List<&2, String>}

def shows_scalar_values():
  {==}

law shows_nested_values:
  {show_value(A.cypher_list{
    [
      A.cypher_integer{1},
      A.cypher_map{[A.cypher_map_entry{"ok", A.cypher_bool{True{}}}]},
    ]
  }) == "[1, {ok: true}]" : String}

def shows_nested_values():
  {==}

law shows_temporal_value:
  {show_value(A.cypher_date{A.cypher_ymd{2026, 11, 27}}) == "DATE '2026-11-27'" : String}

def shows_temporal_value():
  {==}
