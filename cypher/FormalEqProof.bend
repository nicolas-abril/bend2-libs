# The proof that the evaluator's =, <> and IN return every value the semantics
# of FormalEq.bend defines: eq_value, neq_value and in_value, for all values.
# The evaluator's equality (E.ternary_eq_in) is a structural recursion on the
# left value, as the semantics' (S.eq3) is; eq_ok is the induction, and what
# the two write differently (the evaluator's helpers on a map's keys, its
# accumulator in IN) is bridged by the lemmas before it.
#
# This file is written by tools/formal_eq_proof_gen.py.
import Base
import ./Word64.bend as W
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./FormalLaws.bend as L
import ./FormalEq.bend as S

# --- what the evaluator must answer -----------------------------------------------
# as L.defined_as: the semantics' answer where it has one, anything (got)
# where it has none; in the evaluator's three types of answer

def tb(t: S.Truth) -> Maybe<&2, Bool>:
  match t:
    case S.yes{}:
      Some{True{}}
    case S.no{}:
      Some{False{}}
    case S.unknown{}:
      None{}

def dt(s: Maybe<&2, S.Truth>, got: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match s:
    case None{}:
      got
    case Some{t}:
      tb(t)

def db(s: Maybe<&2, Bool>, got: Bool) -> Bool:
  match s:
    case None{}:
      got
    case Some{c}:
      c

def dv(s: Maybe<&2, S.Truth>, got: A.CypherValue) -> A.CypherValue:
  match s:
    case None{}:
      got
    case Some{t}:
      S.truth_value(t)

# the truth an accumulated "one comparison was null" stands for, in IN
def sawt(saw: Bool) -> S.Truth:
  match saw:
    case True{}:
      S.unknown{}
    case False{}:
      S.no{}

# --- small steps -------------------------------------------------------------------

def truth_ok(c: Bool) -> {Some{c} == dt(Some{S.truth(c)}, Some{c}) : Maybe<&2, Bool>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the evaluator's three-valued AND against the lists' and maps' rule
def and_ok(
  s1: Maybe<&2, S.Truth>, s2: Maybe<&2, S.Truth>, +g1: Maybe<&2, Bool>, +g2: Maybe<&2, Bool>,
  +h1: {g1 == dt(s1, g1) : Maybe<&2, Bool>},
  +h2: {g2 == dt(s2, g2) : Maybe<&2, Bool>}
) -> {E.ternary_and(g1, g2) == dt(S.both(s1, s2), E.ternary_and(g1, g2)) : Maybe<&2, Bool>}:
  match s1:
    case None{}:
      {==}
    case Some{t1}:
      match t1:
        case S.yes{}:
          match s2:
            case None{}:
              {==}
            case Some{t2}:
              match t2:
                case S.yes{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, Some{True{}}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.yes{}}, Some{S.yes{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, Some{True{}}, h2) : {E.ternary_and(Some{True{}}, _) == dt(S.both(Some{S.yes{}}, Some{S.yes{}}), E.ternary_and(Some{True{}}, _)) : Maybe<&2, Bool>}
                  {==}
                case S.no{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, Some{True{}}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.yes{}}, Some{S.no{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, Some{False{}}, h2) : {E.ternary_and(Some{True{}}, _) == dt(S.both(Some{S.yes{}}, Some{S.no{}}), E.ternary_and(Some{True{}}, _)) : Maybe<&2, Bool>}
                  {==}
                case S.unknown{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, Some{True{}}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.yes{}}, Some{S.unknown{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, None{}, h2) : {E.ternary_and(Some{True{}}, _) == dt(S.both(Some{S.yes{}}, Some{S.unknown{}}), E.ternary_and(Some{True{}}, _)) : Maybe<&2, Bool>}
                  {==}
        case S.no{}:
          match s2:
            case None{}:
              {==}
            case Some{t2}:
              match t2:
                case S.yes{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, Some{False{}}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.no{}}, Some{S.yes{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, Some{True{}}, h2) : {E.ternary_and(Some{False{}}, _) == dt(S.both(Some{S.no{}}, Some{S.yes{}}), E.ternary_and(Some{False{}}, _)) : Maybe<&2, Bool>}
                  {==}
                case S.no{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, Some{False{}}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.no{}}, Some{S.no{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, Some{False{}}, h2) : {E.ternary_and(Some{False{}}, _) == dt(S.both(Some{S.no{}}, Some{S.no{}}), E.ternary_and(Some{False{}}, _)) : Maybe<&2, Bool>}
                  {==}
                case S.unknown{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, Some{False{}}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.no{}}, Some{S.unknown{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, None{}, h2) : {E.ternary_and(Some{False{}}, _) == dt(S.both(Some{S.no{}}, Some{S.unknown{}}), E.ternary_and(Some{False{}}, _)) : Maybe<&2, Bool>}
                  {==}
        case S.unknown{}:
          match s2:
            case None{}:
              {==}
            case Some{t2}:
              match t2:
                case S.yes{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, None{}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.unknown{}}, Some{S.yes{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, Some{True{}}, h2) : {E.ternary_and(None{}, _) == dt(S.both(Some{S.unknown{}}, Some{S.yes{}}), E.ternary_and(None{}, _)) : Maybe<&2, Bool>}
                  {==}
                case S.no{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, None{}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.unknown{}}, Some{S.no{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, Some{False{}}, h2) : {E.ternary_and(None{}, _) == dt(S.both(Some{S.unknown{}}, Some{S.no{}}), E.ternary_and(None{}, _)) : Maybe<&2, Bool>}
                  {==}
                case S.unknown{}:
                  %Equal.sym(Maybe<&2, Bool>, g1, None{}, h1) : {E.ternary_and(_, g2) == dt(S.both(Some{S.unknown{}}, Some{S.unknown{}}), E.ternary_and(_, g2)) : Maybe<&2, Bool>}
                  %Equal.sym(Maybe<&2, Bool>, g2, None{}, h2) : {E.ternary_and(None{}, _) == dt(S.both(Some{S.unknown{}}, Some{S.unknown{}}), E.ternary_and(None{}, _)) : Maybe<&2, Bool>}
                  {==}

# a comparison made only where a condition holds (the lists' lengths, the
# maps' keys), the answer being false where it does not
def pick_ok(
  ce: Bool, +cs: Bool, +g: Maybe<&2, Bool>, +s: Maybe<&2, S.Truth>,
  hc: {ce == cs : Bool},
  h: {g == dt(s, g) : Maybe<&2, Bool>}
) -> {Bool.pick(Maybe<&2, Bool>, ce, g, Some{False{}}) == dt(Bool.pick(Maybe<&2, S.Truth>, cs, s, Some{S.no{}}), Bool.pick(Maybe<&2, Bool>, ce, g, Some{False{}})) : Maybe<&2, Bool>}:
  match ce:
    case True{}:
      %hc : {g == dt(Bool.pick(Maybe<&2, S.Truth>, _, s, Some{S.no{}}), g) : Maybe<&2, Bool>}
      h
    case False{}:
      %hc : {Some{False{}} == dt(Bool.pick(Maybe<&2, S.Truth>, _, s, Some{S.no{}}), Some{False{}}) : Maybe<&2, Bool>}
      {==}

# the same under the semantics' own condition d (the maps have distinct
# keys), which the evaluator does not look at
def map_ok(
  d: Bool, +ce: Bool, +cs: Bool, +g: Maybe<&2, Bool>, +s: Maybe<&2, S.Truth>,
  hc: {ce == cs : Bool},
  h: {g == dt(s, g) : Maybe<&2, Bool>}
) -> {Bool.pick(Maybe<&2, Bool>, ce, g, Some{False{}}) == dt(Bool.pick(Maybe<&2, S.Truth>, d, Bool.pick(Maybe<&2, S.Truth>, cs, s, Some{S.no{}}), None{}), Bool.pick(Maybe<&2, Bool>, ce, g, Some{False{}})) : Maybe<&2, Bool>}:
  match d:
    case True{}:
      pick_ok(ce, cs, g, s, hc, h)
    case False{}:
      {==}

def nil_ok(d: Bool) -> {Some{False{}} == dt(Bool.pick(Maybe<&2, S.Truth>, d, Some{S.no{}}, None{}), Some{False{}}) : Maybe<&2, Bool>}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

# --- the evaluator's helpers on lists and maps are the semantics' -------------------

def length_ok(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> {E.eq_same_length(xs, ys) == S.same_length(xs, ys) : Bool}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case y <> yr:
          {==}
    case x <> xr:
      match ys:
        case Nil{}:
          {==}
        case y <> yr:
          length_ok(xr, yr)

def count_ok(xs: List<&2, A.CypherMapEntry>, ys: List<&2, A.CypherMapEntry>) -> {E.eq_same_count(xs, ys) == S.same_count(xs, ys) : Bool}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case y <> yr:
          {==}
    case x <> xr:
      match ys:
        case Nil{}:
          {==}
        case y <> yr:
          count_ok(xr, yr)

def has_pick(c: Bool, +x: Bool, +y: Bool, ih: {x == y : Bool}) -> {Bool.pick(Bool, c, True{}, x) == Bool.pick(Bool, c, True{}, y) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

def has_ok(+k: String, ys: List<&2, A.CypherMapEntry>) -> {E.eq_has_key(k, ys) == S.has_key(k, ys) : Bool}:
  match ys:
    case Nil{}:
      {==}
    case A.cypher_map_entry{key, value} <> +rest:
      has_pick(String.eq(k, key), E.eq_has_key(k, rest), S.has_key(k, rest), has_ok(k, rest))

def get_pick(c: Bool, +value: A.CypherValue, +x: A.CypherValue, +y: A.CypherValue, ih: {x == y : A.CypherValue}) -> {Bool.pick(A.CypherValue, c, value, x) == Bool.pick(A.CypherValue, c, value, y) : A.CypherValue}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

def get_ok(+k: String, ys: List<&2, A.CypherMapEntry>) -> {E.eq_key_value(k, ys) == S.pairs_get(k, ys) : A.CypherValue}:
  match ys:
    case Nil{}:
      {==}
    case A.cypher_map_entry{key, value} <> +rest:
      get_pick(String.eq(k, key), value, E.eq_key_value(k, rest), S.pairs_get(k, rest), get_ok(k, rest))

def keys_in_ok(xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> {E.eq_keys_in(xs, ys) == S.keys_in(xs, ys) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case A.cypher_map_entry{+key, value} <> +rest:
      %has_ok(key, ys) : {Bool.and(E.eq_has_key(key, ys), E.eq_keys_in(rest, ys)) == Bool.and(_, S.keys_in(rest, ys)) : Bool}
      %keys_in_ok(rest, ys) : {Bool.and(E.eq_has_key(key, ys), E.eq_keys_in(rest, ys)) == Bool.and(E.eq_has_key(key, ys), _) : Bool}
      {==}

def same_keys_ok(+xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> {E.eq_same_keys(xs, ys) == S.same_keys(xs, ys) : Bool}:
  %count_ok(xs, ys) : {E.eq_same_keys(xs, ys) == Bool.and(_, Bool.and(S.keys_in(xs, ys), S.keys_in(ys, xs))) : Bool}
  %keys_in_ok(xs, ys) : {E.eq_same_keys(xs, ys) == Bool.and(E.eq_same_count(xs, ys), Bool.and(_, S.keys_in(ys, xs))) : Bool}
  %keys_in_ok(ys, xs) : {E.eq_same_keys(xs, ys) == Bool.and(E.eq_same_count(xs, ys), Bool.and(E.eq_keys_in(xs, ys), _)) : Bool}
  {==}

# --- paths --------------------------------------------------------------------------
# the evaluator compares two paths with R.value_eq, element by element

def band_ok(
  s1: Maybe<&2, Bool>, s2: Maybe<&2, Bool>, +g1: Bool, +g2: Bool,
  h1: {g1 == db(s1, g1) : Bool},
  h2: {g2 == db(s2, g2) : Bool}
) -> {Bool.and(g1, g2) == db(S.same_and(s1, s2), Bool.and(g1, g2)) : Bool}:
  match s1:
    case None{}:
      {==}
    case Some{+c1}:
      match s2:
        case None{}:
          {==}
        case Some{+c2}:
          %Equal.sym(Bool, g1, c1, h1) : {Bool.and(_, g2) == db(S.same_and(Some{c1}, Some{c2}), Bool.and(_, g2)) : Bool}
          %Equal.sym(Bool, g2, c2, h2) : {Bool.and(c1, _) == db(S.same_and(Some{c1}, Some{c2}), Bool.and(c1, _)) : Bool}
          {==}

def ident_ok(+x: A.CypherValue, +y: A.CypherValue) -> {R.value_eq(x, y) == db(S.same_identifier(x, y), R.value_eq(x, y)) : Bool}:
  match x:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+xl}:
      match xl:
        case Nil{}:
          {==}
        case +xh <> +xt:
          {==}
    case A.cypher_map{+xm}:
      match xm:
        case Nil{}:
          {==}
        case +xe <> +xr:
          match xe:
            case A.cypher_map_entry{+xk, +xv}:
              {==}
    case A.cypher_node{+xn}:
      match xn:
        case A.cypher_node_value{+x0, +x1, +x2}:
          match y:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              {==}
    case A.cypher_relationship{+xn}:
      match xn:
        case A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}:
          match y:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              {==}
    case A.cypher_path{+x0}:
      {==}

def path_ok(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> {R.value_eq(A.cypher_path{xs}, A.cypher_path{ys}) == db(S.same_path(xs, ys), R.value_eq(A.cypher_path{xs}, A.cypher_path{ys})) : Bool}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case y <> yr:
          {==}
    case +x <> +xr:
      match ys:
        case Nil{}:
          {==}
        case +y <> +yr:
          band_ok(S.same_identifier(x, y), S.same_path(xr, yr), R.value_eq(x, y), R.value_eq(A.cypher_path{xr}, A.cypher_path{yr}), ident_ok(x, y), path_ok(xr, yr))

def path_fin(s: Maybe<&2, Bool>, +g: Bool, h: {g == db(s, g) : Bool}) -> {Some{g} == dt(S.same_truth(s), Some{g}) : Maybe<&2, Bool>}:
  match s:
    case None{}:
      {==}
    case Some{c}:
      match c:
        case True{}:
          %h : {Some{g} == Some{_} : Maybe<&2, Bool>}
          {==}
        case False{}:
          %h : {Some{g} == Some{_} : Maybe<&2, Bool>}
          {==}

# --- [[a = b]] ----------------------------------------------------------------------

def eq_ok(+a: A.CypherValue, +b: A.CypherValue, inside: Bool) -> {E.ternary_eq_in(a, b, inside) == dt(S.eq3(a, b, inside), E.ternary_eq_in(a, b, inside)) : Maybe<&2, Bool>}:
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{True{}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{False{}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          truth_ok(W.w_eq(x0, y0))
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          truth_ok(String.eq(x0, y0))
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+yl}:
          match yl:
            case Nil{}:
              {==}
            case +yh <> +yt:
              {==}
        case A.cypher_map{+ym}:
          match ym:
            case Nil{}:
              {==}
            case +ye <> +yr:
              match ye:
                case A.cypher_map_entry{+yk, +yv}:
                  {==}
        case A.cypher_node{+yn}:
          match yn:
            case A.cypher_node_value{+y0, +y1, +y2}:
              {==}
        case A.cypher_relationship{+yn}:
          match yn:
            case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
              {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+xl}:
      match xl:
        case Nil{}:
          match b:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              {==}
        case +xh <> +xt:
          match b:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  match inside:
                    case True{}:
                      and_ok(S.eq3(xh, yh, False{}), S.eq3(A.cypher_list{xt}, A.cypher_list{yt}, True{}), E.ternary_eq_in(xh, yh, False{}), E.ternary_eq_in(A.cypher_list{xt}, A.cypher_list{yt}, True{}), eq_ok(xh, yh, False{}), eq_ok(A.cypher_list{xt}, A.cypher_list{yt}, True{}))
                    case False{}:
                      pick_ok(E.eq_same_length(xt, yt), S.same_length(xt, yt), E.ternary_and(E.ternary_eq_in(xh, yh, False{}), E.ternary_eq_in(A.cypher_list{xt}, A.cypher_list{yt}, True{})), S.both(S.eq3(xh, yh, False{}), S.eq3(A.cypher_list{xt}, A.cypher_list{yt}, True{})), length_ok(xt, yt), and_ok(S.eq3(xh, yh, False{}), S.eq3(A.cypher_list{xt}, A.cypher_list{yt}, True{}), E.ternary_eq_in(xh, yh, False{}), E.ternary_eq_in(A.cypher_list{xt}, A.cypher_list{yt}, True{}), eq_ok(xh, yh, False{}), eq_ok(A.cypher_list{xt}, A.cypher_list{yt}, True{})))
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              {==}
    case A.cypher_map{+xm}:
      match xm:
        case Nil{}:
          match b:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      match inside:
                        case True{}:
                          {==}
                        case False{}:
                          nil_ok(S.distinct_keys(A.cypher_map_entry{yk, yv} <> yr))
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              {==}
        case +xe <> +xr:
          match xe:
            case A.cypher_map_entry{+xk, +xv}:
              match b:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
                  {==}
                case A.cypher_integer{+y0}:
                  {==}
                case A.cypher_float{+y0}:
                  {==}
                case A.cypher_string{+y0}:
                  {==}
                case A.cypher_bytes{+y0}:
                  {==}
                case A.cypher_date{+y0}:
                  {==}
                case A.cypher_time{+y0, +y1}:
                  {==}
                case A.cypher_local_time{+y0}:
                  {==}
                case A.cypher_local_datetime{+y0, +y1}:
                  {==}
                case A.cypher_datetime{+y0, +y1, +y2, +y3}:
                  {==}
                case A.cypher_duration{+y0}:
                  {==}
                case A.cypher_point{+y0}:
                  {==}
                case A.cypher_list{+yl}:
                  match yl:
                    case Nil{}:
                      {==}
                    case +yh <> +yt:
                      {==}
                case A.cypher_map{+ym}:
                  match inside:
                    case True{}:
                      %get_ok(xk, ym) : {E.ternary_and(E.ternary_eq_in(xv, E.eq_key_value(xk, ym), False{}), E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{})) == dt(S.both(S.eq3(xv, _, False{}), S.eq3(A.cypher_map{xr}, A.cypher_map{ym}, True{})), E.ternary_and(E.ternary_eq_in(xv, E.eq_key_value(xk, ym), False{}), E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{}))) : Maybe<&2, Bool>}
                      and_ok(S.eq3(xv, E.eq_key_value(xk, ym), False{}), S.eq3(A.cypher_map{xr}, A.cypher_map{ym}, True{}), E.ternary_eq_in(xv, E.eq_key_value(xk, ym), False{}), E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{}), eq_ok(xv, E.eq_key_value(xk, ym), False{}), eq_ok(A.cypher_map{xr}, A.cypher_map{ym}, True{}))
                    case False{}:
                      %get_ok(xk, ym) : {Bool.pick(Maybe<&2, Bool>, E.eq_same_keys(A.cypher_map_entry{xk, xv} <> xr, ym), E.ternary_and(E.ternary_eq_in(xv, E.eq_key_value(xk, ym), False{}), E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{})), Some{False{}}) == dt(Bool.pick(Maybe<&2, S.Truth>, Bool.and(S.distinct_keys(A.cypher_map_entry{xk, xv} <> xr), S.distinct_keys(ym)), Bool.pick(Maybe<&2, S.Truth>, S.same_keys(A.cypher_map_entry{xk, xv} <> xr, ym), S.both(S.eq3(xv, _, False{}), S.eq3(A.cypher_map{xr}, A.cypher_map{ym}, True{})), Some{S.no{}}), None{}), Bool.pick(Maybe<&2, Bool>, E.eq_same_keys(A.cypher_map_entry{xk, xv} <> xr, ym), E.ternary_and(E.ternary_eq_in(xv, E.eq_key_value(xk, ym), False{}), E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{})), Some{False{}})) : Maybe<&2, Bool>}
                      map_ok(Bool.and(S.distinct_keys(A.cypher_map_entry{xk, xv} <> xr), S.distinct_keys(ym)), E.eq_same_keys(A.cypher_map_entry{xk, xv} <> xr, ym), S.same_keys(A.cypher_map_entry{xk, xv} <> xr, ym), E.ternary_and(E.ternary_eq_in(xv, E.eq_key_value(xk, ym), False{}), E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{})), S.both(S.eq3(xv, E.eq_key_value(xk, ym), False{}), S.eq3(A.cypher_map{xr}, A.cypher_map{ym}, True{})), same_keys_ok(A.cypher_map_entry{xk, xv} <> xr, ym), and_ok(S.eq3(xv, E.eq_key_value(xk, ym), False{}), S.eq3(A.cypher_map{xr}, A.cypher_map{ym}, True{}), E.ternary_eq_in(xv, E.eq_key_value(xk, ym), False{}), E.ternary_eq_in(A.cypher_map{xr}, A.cypher_map{ym}, True{}), eq_ok(xv, E.eq_key_value(xk, ym), False{}), eq_ok(A.cypher_map{xr}, A.cypher_map{ym}, True{})))
                case A.cypher_node{+yn}:
                  match yn:
                    case A.cypher_node_value{+y0, +y1, +y2}:
                      {==}
                case A.cypher_relationship{+yn}:
                  match yn:
                    case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                      {==}
                case A.cypher_path{+y0}:
                  {==}
    case A.cypher_node{+xn}:
      match xn:
        case A.cypher_node_value{+x0, +x1, +x2}:
          match b:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  truth_ok(String.eq(x0, y0))
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              {==}
    case A.cypher_relationship{+xn}:
      match xn:
        case A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}:
          match b:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  truth_ok(String.eq(x0, y0))
            case A.cypher_path{+y0}:
              {==}
    case A.cypher_path{+xp}:
      match xp:
        case Nil{}:
          match b:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              path_fin(S.same_path(Nil{}, y0), R.value_eq(A.cypher_path{Nil{}}, A.cypher_path{y0}), path_ok(Nil{}, y0))
        case +xh <> +xt:
          match b:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+y0}:
              {==}
            case A.cypher_float{+y0}:
              {==}
            case A.cypher_string{+y0}:
              {==}
            case A.cypher_bytes{+y0}:
              {==}
            case A.cypher_date{+y0}:
              {==}
            case A.cypher_time{+y0, +y1}:
              {==}
            case A.cypher_local_time{+y0}:
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              {==}
            case A.cypher_duration{+y0}:
              {==}
            case A.cypher_point{+y0}:
              {==}
            case A.cypher_list{+yl}:
              match yl:
                case Nil{}:
                  {==}
                case +yh <> +yt:
                  {==}
            case A.cypher_map{+ym}:
              match ym:
                case Nil{}:
                  {==}
                case +ye <> +yr:
                  match ye:
                    case A.cypher_map_entry{+yk, +yv}:
                      {==}
            case A.cypher_node{+yn}:
              match yn:
                case A.cypher_node_value{+y0, +y1, +y2}:
                  {==}
            case A.cypher_relationship{+yn}:
              match yn:
                case A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}:
                  {==}
            case A.cypher_path{+y0}:
              path_fin(S.same_path(xh <> xt, y0), R.value_eq(A.cypher_path{xh <> xt}, A.cypher_path{y0}), path_ok(xh <> xt, y0))

def eq_fin(s: Maybe<&2, S.Truth>, +g: Maybe<&2, Bool>, h: {g == dt(s, g) : Maybe<&2, Bool>}) -> {R.eval_ok{E.ternary_value(False{}, g)} == L.defined_as(S.answer(s), R.eval_ok{E.ternary_value(False{}, g)}) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{t}:
      match t:
        case S.yes{}:
          %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {R.eval_ok{E.ternary_value(False{}, _)} == L.defined_as(S.answer(Some{S.yes{}}), R.eval_ok{E.ternary_value(False{}, _)}) : R.CypherEval<A.CypherValue>}
          {==}
        case S.no{}:
          %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {R.eval_ok{E.ternary_value(False{}, _)} == L.defined_as(S.answer(Some{S.no{}}), R.eval_ok{E.ternary_value(False{}, _)}) : R.CypherEval<A.CypherValue>}
          {==}
        case S.unknown{}:
          %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {R.eval_ok{E.ternary_value(False{}, _)} == L.defined_as(S.answer(Some{S.unknown{}}), R.eval_ok{E.ternary_value(False{}, _)}) : R.CypherEval<A.CypherValue>}
          {==}

def eq_value(+a: A.CypherValue, +b: A.CypherValue) -> {E.apply_binary(A.binary_eq{}, a, b) == L.defined_as(S.v_eq(a, b), E.apply_binary(A.binary_eq{}, a, b)) : R.CypherEval<A.CypherValue>}:
  eq_fin(S.eq3(a, b, False{}), E.ternary_eq_in(a, b, False{}), eq_ok(a, b, False{}))

# --- [[a <> b]] ---------------------------------------------------------------------

def neq_fin(s: Maybe<&2, S.Truth>, +g: Maybe<&2, Bool>, h: {g == dt(s, g) : Maybe<&2, Bool>}) -> {R.eval_ok{E.ternary_value(True{}, g)} == L.defined_as(S.answer(S.negated(s)), R.eval_ok{E.ternary_value(True{}, g)}) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{t}:
      match t:
        case S.yes{}:
          %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {R.eval_ok{E.ternary_value(True{}, _)} == L.defined_as(S.answer(S.negated(Some{S.yes{}})), R.eval_ok{E.ternary_value(True{}, _)}) : R.CypherEval<A.CypherValue>}
          {==}
        case S.no{}:
          %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {R.eval_ok{E.ternary_value(True{}, _)} == L.defined_as(S.answer(S.negated(Some{S.no{}})), R.eval_ok{E.ternary_value(True{}, _)}) : R.CypherEval<A.CypherValue>}
          {==}
        case S.unknown{}:
          %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {R.eval_ok{E.ternary_value(True{}, _)} == L.defined_as(S.answer(S.negated(Some{S.unknown{}})), R.eval_ok{E.ternary_value(True{}, _)}) : R.CypherEval<A.CypherValue>}
          {==}

def neq_value(+a: A.CypherValue, +b: A.CypherValue) -> {E.apply_binary(A.binary_neq{}, a, b) == L.defined_as(S.v_neq(a, b), E.apply_binary(A.binary_neq{}, a, b)) : R.CypherEval<A.CypherValue>}:
  neq_fin(S.eq3(a, b, False{}), E.ternary_eq_in(a, b, False{}), eq_ok(a, b, False{}))

# --- [[a IN b]] ---------------------------------------------------------------------
# The evaluator walks the list with an accumulator (saw: one comparison was
# null so far); the semantics folds from the right. in_ok is the walk from
# any accumulator, f in in_step the walk over the rest of the list.

def in_step(
  s: Maybe<&2, S.Truth>, sr: Maybe<&2, S.Truth>, saw: Bool, +g: Maybe<&2, Bool>, f: Bool -> A.CypherValue,
  h: {g == dt(s, g) : Maybe<&2, Bool>},
  ih_null: {f(True{}) == dv(S.either(Some{S.unknown{}}, sr), f(True{})) : A.CypherValue},
  ih_none: {f(False{}) == dv(S.either(Some{S.no{}}, sr), f(False{})) : A.CypherValue}
) -> {Bool.pick(A.CypherValue, E.ternary_is_true(g), A.cypher_bool{True{}}, f(Bool.or(saw, E.ternary_is_unknown(g)))) == dv(S.either(Some{sawt(saw)}, S.either(s, sr)), Bool.pick(A.CypherValue, E.ternary_is_true(g), A.cypher_bool{True{}}, f(Bool.or(saw, E.ternary_is_unknown(g))))) : A.CypherValue}:
  match s:
    case None{}:
      {==}
    case Some{t}:
      match t:
        case S.yes{}:
          match sr:
            case None{}:
              {==}
            case Some{tr}:
              match tr:
                case S.yes{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.yes{}}, Some{S.yes{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      {==}
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.yes{}}, Some{S.yes{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      {==}
                case S.no{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.yes{}}, Some{S.no{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      {==}
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.yes{}}, Some{S.no{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      {==}
                case S.unknown{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.yes{}}, Some{S.unknown{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      {==}
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{True{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.yes{}}, Some{S.unknown{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      {==}
        case S.no{}:
          match sr:
            case None{}:
              {==}
            case Some{tr}:
              match tr:
                case S.yes{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.no{}}, Some{S.yes{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.no{}}, Some{S.yes{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_none
                case S.no{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.no{}}, Some{S.no{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.no{}}, Some{S.no{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_none
                case S.unknown{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.no{}}, Some{S.unknown{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, Some{False{}}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.no{}}, Some{S.unknown{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_none
        case S.unknown{}:
          match sr:
            case None{}:
              {==}
            case Some{tr}:
              match tr:
                case S.yes{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.unknown{}}, Some{S.yes{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.unknown{}}, Some{S.yes{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                case S.no{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.unknown{}}, Some{S.no{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.unknown{}}, Some{S.no{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                case S.unknown{}:
                  match saw:
                    case True{}:
                      %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(True{})}, S.either(Some{S.unknown{}}, Some{S.unknown{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(True{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null
                    case False{}:
                      %Equal.sym(Maybe<&2, Bool>, g, None{}, h) : {Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_)))) == dv(S.either(Some{sawt(False{})}, S.either(Some{S.unknown{}}, Some{S.unknown{}})), Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, f(Bool.or(False{}, E.ternary_is_unknown(_))))) : A.CypherValue}
                      ih_null

def in_ok(items: List<&2, A.CypherValue>, +needle: A.CypherValue, saw: Bool) -> {E.membership_go(needle, items, saw) == dv(S.either(Some{sawt(saw)}, S.in3(needle, items)), E.membership_go(needle, items, saw)) : A.CypherValue}:
  match items:
    case Nil{}:
      match saw:
        case True{}:
          {==}
        case False{}:
          {==}
    case +item <> +rest:
      in_step(S.eq3(needle, item, False{}), S.in3(needle, rest), saw, E.ternary_eq_in(needle, item, False{}), sw => E.membership_go(needle, rest, sw), eq_ok(needle, item, False{}), in_ok(rest, needle, True{}), in_ok(rest, needle, False{}))

def in_fin(m: Maybe<&2, S.Truth>, +got: A.CypherValue, h: {got == dv(S.either(Some{S.no{}}, m), got) : A.CypherValue}) -> {R.eval_ok{got} == L.defined_as(S.answer(m), R.eval_ok{got}) : R.CypherEval<A.CypherValue>}:
  match m:
    case None{}:
      {==}
    case Some{t}:
      match t:
        case S.yes{}:
          Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, x => R.eval_ok{x}, got, A.cypher_bool{True{}}, h)
        case S.no{}:
          Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, x => R.eval_ok{x}, got, A.cypher_bool{False{}}, h)
        case S.unknown{}:
          Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, x => R.eval_ok{x}, got, A.cypher_null{}, h)

def in_value(+a: A.CypherValue, +b: A.CypherValue) -> {E.apply_binary(A.binary_in{}, a, b) == L.defined_as(S.v_in(a, b), E.apply_binary(A.binary_in{}, a, b)) : R.CypherEval<A.CypherValue>}:
  match b:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+y0}:
      {==}
    case A.cypher_integer{+y0}:
      {==}
    case A.cypher_float{+y0}:
      {==}
    case A.cypher_string{+y0}:
      {==}
    case A.cypher_bytes{+y0}:
      {==}
    case A.cypher_date{+y0}:
      {==}
    case A.cypher_time{+y0, +y1}:
      {==}
    case A.cypher_local_time{+y0}:
      {==}
    case A.cypher_local_datetime{+y0, +y1}:
      {==}
    case A.cypher_datetime{+y0, +y1, +y2, +y3}:
      {==}
    case A.cypher_duration{+y0}:
      {==}
    case A.cypher_point{+y0}:
      {==}
    case A.cypher_list{+y0}:
      in_fin(S.in3(a, y0), E.membership_go(a, y0, False{}), in_ok(y0, a, False{}))
    case A.cypher_map{+y0}:
      {==}
    case A.cypher_node{+y0}:
      {==}
    case A.cypher_relationship{+y0}:
      {==}
    case A.cypher_path{+y0}:
      {==}
