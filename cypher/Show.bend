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

# A rendering is built as a list of pieces, the last first, and joined once at
# the end (appending to a growing string would copy it at every item).
def show_join(pieces: List<&2, String>, acc: String) -> String:
  match pieces:
    case Nil{}:
      acc
    case piece <> rest:
      show_join(rest, String.append(piece, acc))

def show_bytes_go(bytes: List<&2, U32>, +pieces: List<&2, String>) -> String:
  match bytes:
    case Nil{}:
      show_join("]" <> pieces, "")
    case number <> rest:
      show_bytes_go(rest, I.integer_show(A.int(number)) <> ", " <> pieces)

def show_bytes(bytes: List<&2, U32>) -> String:
  match bytes:
    case Nil{}:
      "[]"
    case number <> rest:
      show_bytes_go(rest, [I.integer_show(A.int(number)), "["])

# show_value_mode: the value alone; show_items_mode: the value is the rest of a
# list, path or map whose earlier items are rendered in pieces (last first,
# the opening bracket included)
type CypherShowMode is Data:
  show_value_mode{}
  show_items_mode{pieces: List<&2, String>}

# the pieces before an item: the opening bracket, or a separator
def show_open(mode: CypherShowMode, +open: String) -> List<&2, String>:
  match mode:
    case show_value_mode{}:
      [open]
    case show_items_mode{pieces}:
      ", " <> pieces

# a collection with no more items
def show_close(mode: CypherShowMode, +open: String, +close: String) -> String:
  match mode:
    case show_value_mode{}:
      open ++ close
    case show_items_mode{pieces}:
      show_join(close <> pieces, "")

# A structural recursion on the value: an item of a list, path or map is
# rendered on its own, then the walk goes on with the collection's rest.
def show_go(
  +value: A.CypherValue,
  mode: CypherShowMode
) -> String:
  match value:
    case A.cypher_null{}:
      "null"
    case A.cypher_bool{flag}:
      match flag:
        case True{}:
          "true"
        case False{}:
          "false"
    case A.cypher_integer{_}:
      I.integer_show(value)
    case A.cypher_float{number}:
      FL.show(number)
    case A.cypher_string{text}:
      show_string(text)
    case A.cypher_bytes{bytes}:
      show_bytes(bytes)
    case A.cypher_date{_}:
      "DATE " ++ show_string(T.show_temporal_text(value))
    case A.cypher_time{_, _}:
      "TIME " ++ show_string(T.show_temporal_text(value))
    case A.cypher_local_time{_}:
      "LOCALTIME " ++ show_string(T.show_temporal_text(value))
    case A.cypher_local_datetime{_, _}:
      "LOCALDATETIME " ++ show_string(T.show_temporal_text(value))
    case A.cypher_datetime{_, _, _, _}:
      "DATETIME " ++ show_string(T.show_temporal_text(value))
    case A.cypher_duration{_}:
      "DURATION " ++ show_string(T.show_temporal_text(value))
    case A.cypher_point{text}:
      "POINT " ++ show_string(text)
    case A.cypher_list{values}:
      match values:
        case Nil{}:
          show_close(mode, "[", "]")
        case item <> rest:
          show_go(A.cypher_list{rest}, show_items_mode{show_go(item, show_value_mode{}) <> show_open(mode, "[")})
    case A.cypher_map{entries}:
      match entries:
        case Nil{}:
          show_close(mode, "{", "}")
        case A.cypher_map_entry{key, item} <> rest:
          show_go(A.cypher_map{rest}, show_items_mode{(key ++ ": " ++ show_go(item, show_value_mode{})) <> show_open(mode, "{")})
    case A.cypher_node{A.cypher_node_value{id, labels, _}}:
      "node(" ++ id ++ ":" ++ show_labels(labels) ++ ")"
    case A.cypher_relationship{A.cypher_relationship_value{id, kind, start, end, _}}:
      "relationship(" ++ id ++ ":" ++ kind ++ ":" ++ start ++ "->" ++ end ++ ")"
    case A.cypher_path{values}:
      match values:
        case Nil{}:
          show_close(mode, "[", "]")
        case item <> rest:
          show_go(A.cypher_path{rest}, show_items_mode{show_go(item, show_value_mode{}) <> show_open(mode, "[")})

def show_value(+value: A.CypherValue) -> String:
  show_go(value, show_value_mode{})

def show_values(values: List<&2, A.CypherValue>) -> String:
  show_value(A.cypher_list{values})
