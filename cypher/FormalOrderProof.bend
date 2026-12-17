# <, <=, > and >=: the evaluator's answers are FormalOrder.bend's. (The case
# analyses between "gen" and "end" lines are tools/formal_gen.py's.)
import Base
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Temporal.bend as T
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Outcome.bend as O
import ./FormalOrder.bend as FO

# the evaluator's comparison
def cmp3(s: FO.Standing) -> E.CypherCmp3:
  match s:
    case FO.before{}:
      E.cmp3_order{LT{}}
    case FO.same{}:
      E.cmp3_order{EQ{}}
    case FO.after{}:
      E.cmp3_order{GT{}}
    case FO.unordered{}:
      E.cmp3_false{}
    case FO.incomparable{}:
      E.cmp3_null{}

# it is the semantics' one, where there is one
def Agree(m: Maybe<&2, FO.Standing>, x: E.CypherCmp3) -> Type:
  match m:
    case None{}:
      Unit
    case Some{s}:
      {x == cmp3(s) : E.CypherCmp3}

def standing_ok(c: Cmp) -> {E.cmp3_order{c} == cmp3(FO.standing(c)) : E.CypherCmp3}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# a comparison of numbers, where nan says whether one is NaN
def numbers_ok(nan: Bool, +c: Cmp) -> {E.cmp_scalar.order(Some{c}, nan) == cmp3(FO.of_numbers(nan, c)) : E.CypherCmp3}:
  match nan:
    case True{}:
      {==}
    case False{}:
      standing_ok(c)

def or_false(c: Bool) -> {c == Bool.or(c, False{}) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def float_int_ok(+x: FL.F64, +n: W.W64) -> {E.cmp_scalar.order(Some{FL.f64_cmp_i64(x, n)}, Bool.or(FL.is_nan(x), False{})) == cmp3(FO.of_numbers(FL.is_nan(x), FL.f64_cmp_i64(x, n))) : E.CypherCmp3}:
  %or_false(FL.is_nan(x)) : {E.cmp_scalar.order(Some{FL.f64_cmp_i64(x, n)}, _) == cmp3(FO.of_numbers(FL.is_nan(x), FL.f64_cmp_i64(x, n))) : E.CypherCmp3}
  numbers_ok(FL.is_nan(x), FL.f64_cmp_i64(x, n))

def floats_nan(nx: Bool, ny: Bool, +x: FL.F64, +y: FL.F64) -> {E.cmp_scalar.order(R.runtime_float_compare_nan(nx, ny, x, y), Bool.or(nx, ny)) == cmp3(FO.of_numbers(Bool.or(nx, ny), FO.float_cmp(x, y))) : E.CypherCmp3}:
  match nx ny:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      standing_ok(FO.float_cmp(x, y))

def temporal_ok(m: Maybe<&2, Cmp>) -> {E.cmp_scalar.order(m, False{}) == cmp3(FO.temporal_order(m)) : E.CypherCmp3}:
  match m:
    case None{}:
      {==}
    case Some{c}:
      standing_ok(c)

def text_step(less: Bool, equal: Bool, +s: FO.Standing, +c: Cmp, ih: {E.cmp3_order{c} == cmp3(s) : E.CypherCmp3}) -> {E.cmp3_order{Bool.pick(Cmp, less, LT{}, Bool.pick(Cmp, equal, c, GT{}))} == cmp3(Bool.pick(FO.Standing, less, FO.before{}, Bool.pick(FO.Standing, equal, s, FO.after{}))) : E.CypherCmp3}:
  match less equal:
    case True{} _:
      {==}
    case False{} True{}:
      ih
    case False{} False{}:
      {==}

def text_ok(x: String, y: String) -> {E.cmp3_order{R.runtime_string_compare(x, y)} == cmp3(FO.text_order(x, y)) : E.CypherCmp3}:
  match x y:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+c, +xs} SCon{+d, +ys}:
      text_step(U32.is_lt(Char.to_u32(c), Char.to_u32(d)), Char.is_eq(c, d), FO.text_order(xs, ys), R.runtime_string_compare(xs, ys), text_ok(xs, ys))

# lists: the first elements that are not the same decide
def then_ok(m: Maybe<&2, FO.Standing>, n: Maybe<&2, FO.Standing>, +x: E.CypherCmp3, +y: E.CypherCmp3, h: Agree(m, x), hn: Agree(n, y)) -> Agree(FO.then(m, n), E.cmp3_then(x, _ => y)):
  match m:
    case None{}:
      Unit{}
    case Some{FO.same{}}:
      %Equal.sym(E.CypherCmp3, x, E.cmp3_order{EQ{}}, h) : Agree(n, E.cmp3_then(_, _ => y))
      hn
    case Some{FO.before{}}:
      %Equal.sym(E.CypherCmp3, x, E.cmp3_order{LT{}}, h) : {E.cmp3_then(_, _ => y) == E.cmp3_order{LT{}} : E.CypherCmp3}
      {==}
    case Some{FO.after{}}:
      %Equal.sym(E.CypherCmp3, x, E.cmp3_order{GT{}}, h) : {E.cmp3_then(_, _ => y) == E.cmp3_order{GT{}} : E.CypherCmp3}
      {==}
    case Some{FO.unordered{}}:
      %Equal.sym(E.CypherCmp3, x, E.cmp3_false{}, h) : {E.cmp3_then(_, _ => y) == E.cmp3_false{} : E.CypherCmp3}
      {==}
    case Some{FO.incomparable{}}:
      %Equal.sym(E.CypherCmp3, x, E.cmp3_null{}, h) : {E.cmp3_then(_, _ => y) == E.cmp3_null{} : E.CypherCmp3}
      {==}

# maps: one with a null is incomparable
def null_step(+k: String, +a: A.CypherValue, +rest: List<&2, A.CypherMapEntry>, ih: {FO.has_null(rest) == E.cmp_map_has_null(rest) : Bool}) -> {FO.has_null(A.cypher_map_entry{k, a} <> rest) == E.cmp_map_has_null(A.cypher_map_entry{k, a} <> rest) : Bool}:
  # gen: null_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      ih
    case A.cypher_integer{+x0}:
      ih
    case A.cypher_float{+x0}:
      ih
    case A.cypher_string{+x0}:
      ih
    case A.cypher_bytes{+x0}:
      ih
    case A.cypher_date{+x0}:
      ih
    case A.cypher_time{+x0, +x1}:
      ih
    case A.cypher_local_time{+x0}:
      ih
    case A.cypher_local_datetime{+x0, +x1}:
      ih
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      ih
    case A.cypher_duration{+x0}:
      ih
    case A.cypher_point{+x0}:
      ih
    case A.cypher_list{+x0}:
      ih
    case A.cypher_map{+x0}:
      ih
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      ih
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      ih
    case A.cypher_path{+x0}:
      ih
  # end

def null_ok(entries: List<&2, A.CypherMapEntry>) -> {FO.has_null(entries) == E.cmp_map_has_null(entries) : Bool}:
  match entries:
    case Nil{}:
      {==}
    case A.cypher_map_entry{k, v} <> +rest:
      null_step(k, v, rest, null_ok(rest))

def head_flag(c: Bool, +y: E.CypherCmp3) -> Agree(Bool.pick(Maybe<&2, FO.Standing>, c, Some{FO.incomparable{}}, None{}), Bool.pick(E.CypherCmp3, c, E.cmp3_null{}, y)):
  match c:
    case True{}:
      {==}
    case False{}:
      Unit{}

def then_flag(c: Bool, +y: E.CypherCmp3, next: Unit -> E.CypherCmp3) -> Agree(Bool.pick(Maybe<&2, FO.Standing>, c, Some{FO.incomparable{}}, None{}), E.cmp3_then(Bool.pick(E.CypherCmp3, c, E.cmp3_null{}, y), next)):
  match c:
    case True{}:
      {==}
    case False{}:
      Unit{}

def head_ok(c: Bool, d: Bool, +y: E.CypherCmp3, h: {c == d : Bool}) -> Agree(Bool.pick(Maybe<&2, FO.Standing>, c, Some{FO.incomparable{}}, None{}), Bool.pick(E.CypherCmp3, d, E.cmp3_null{}, y)):
  %h : Agree(Bool.pick(Maybe<&2, FO.Standing>, c, Some{FO.incomparable{}}, None{}), Bool.pick(E.CypherCmp3, _, E.cmp3_null{}, y))
  head_flag(c, y)

def head_then(c: Bool, d: Bool, +y: E.CypherCmp3, next: Unit -> E.CypherCmp3, h: {c == d : Bool}) -> Agree(Bool.pick(Maybe<&2, FO.Standing>, c, Some{FO.incomparable{}}, None{}), E.cmp3_then(Bool.pick(E.CypherCmp3, d, E.cmp3_null{}, y), next)):
  %h : Agree(Bool.pick(Maybe<&2, FO.Standing>, c, Some{FO.incomparable{}}, None{}), E.cmp3_then(Bool.pick(E.CypherCmp3, _, E.cmp3_null{}, y), next))
  then_flag(c, y, next)

def or_ok(+a: Bool, +b: Bool, +c: Bool, +d: Bool, h: {a == b : Bool}, k: {c == d : Bool}) -> {Bool.or(a, c) == Bool.or(b, d) : Bool}:
  %h : {Bool.or(a, c) == Bool.or(_, d) : Bool}
  %k : {Bool.or(a, c) == Bool.or(a, _) : Bool}
  {==}

def maps_ok(xs: List<&2, A.CypherMapEntry>, +ys: List<&2, A.CypherMapEntry>) -> Agree(FO.stand(A.cypher_map{xs}, A.cypher_map{ys}), E.compare3(A.cypher_map{xs}, A.cypher_map{ys})):
  match xs:
    case Nil{}:
      head_ok(FO.has_null(ys), E.cmp_map_has_null(ys), E.cmp_map_keys(Nil{}, ys), null_ok(ys))
    case A.cypher_map_entry{+k, +v} <> +rest:
      +all : List<&2, A.CypherMapEntry> = A.cypher_map_entry{k, v} <> rest
      +values : List<&2, A.CypherValue> = E.cmp_entry_values(E.cmp_entries_sort(ys))
      +position : U32 = E.cmp_rank(k, rest, all)
      head_then(
        Bool.or(FO.has_null(all), FO.has_null(ys)),
        Bool.or(E.cmp_map_has_null(all), E.cmp_map_has_null(ys)),
        E.cmp_map_keys(all, ys),
        _ => E.compare3_in(A.cypher_map{rest}, A.cypher_map{ys}, E.cmp_map_rest{all, values, E.cmp_best_add(E.cmp_best{4294967295, E.cmp3_order{EQ{}}}, position, E.compare3_in(v, E.cmp_nth(values, position), E.cmp_values{}))}),
        or_ok(FO.has_null(all), E.cmp_map_has_null(all), FO.has_null(ys), E.cmp_map_has_null(ys), null_ok(all), null_ok(ys))
      )

# how two values stand
def stand_ok(+a: A.CypherValue, +b: A.CypherValue) -> Agree(FO.stand(a, b), E.compare3(a, b)):
  # gen: stand_cases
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          standing_ok(W.i64_cmp(x0, y0))
        case A.cypher_float{+y0}:
          numbers_ok(FL.is_nan(y0), FL.i64_cmp_f64(x0, y0))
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          float_int_ok(x0, y0)
        case A.cypher_float{+y0}:
          floats_nan(FL.is_nan(x0), FL.is_nan(y0), x0, y0)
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          text_ok(x0, y0)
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          Unit{}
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          temporal_ok(T.temporal_order(False{}, A.cypher_date{x0}, A.cypher_date{y0}))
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          temporal_ok(T.temporal_order(False{}, A.cypher_time{x0, x1}, A.cypher_time{y0, y1}))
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          temporal_ok(T.temporal_order(False{}, A.cypher_local_time{x0}, A.cypher_local_time{y0}))
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          temporal_ok(T.temporal_order(False{}, A.cypher_local_datetime{x0, x1}, A.cypher_local_datetime{y0, y1}))
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          temporal_ok(T.temporal_order(False{}, A.cypher_datetime{x0, x1, x2, x3}, A.cypher_datetime{y0, y1, y2, y3}))
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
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
          Unit{}
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{Nil{}}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0 <> +x1}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          then_ok(FO.stand(x0, y0), FO.stand(A.cypher_list{x1}, A.cypher_list{y1}), E.compare3(x0, y0), E.compare3(A.cypher_list{x1}, A.cypher_list{y1}), stand_ok(x0, y0), stand_ok(A.cypher_list{x1}, A.cypher_list{y1}))
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{Nil{}}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          maps_ok(Nil{}, y0)
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{A.cypher_map_entry{+x0, +x1} <> +x2}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          maps_ok(A.cypher_map_entry{x0, x1} <> x2, y0)
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          Unit{}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          Unit{}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          Unit{}
  # end

# --- the operators ------------------------------------------------------------------

def lt_cases(s: FO.Standing) -> O.Right(FO.read(Some{s}, True{}, False{}, False{}), E.apply_comparison3(A.binary_lt{}, cmp3(s))):
  match s:
    case FO.before{}:
      {==}
    case FO.same{}:
      {==}
    case FO.after{}:
      {==}
    case FO.unordered{}:
      {==}
    case FO.incomparable{}:
      {==}

def lt_read(m: Maybe<&2, FO.Standing>, +x: E.CypherCmp3, h: Agree(m, x)) -> O.Right(FO.read(m, True{}, False{}, False{}), E.apply_comparison3(A.binary_lt{}, x)):
  match m:
    case None{}:
      Unit{}
    case Some{+s}:
      %Equal.sym(E.CypherCmp3, x, cmp3(s), h) : O.Right(FO.read(Some{s}, True{}, False{}, False{}), E.apply_comparison3(A.binary_lt{}, _))
      lt_cases(s)

def lt_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FO.v_lt(a, b), E.apply_binary(A.binary_lt{}, a, b)):
  lt_read(FO.stand(a, b), E.compare3(a, b), stand_ok(a, b))

def le_cases(s: FO.Standing) -> O.Right(FO.read(Some{s}, True{}, True{}, False{}), E.apply_comparison3(A.binary_le{}, cmp3(s))):
  match s:
    case FO.before{}:
      {==}
    case FO.same{}:
      {==}
    case FO.after{}:
      {==}
    case FO.unordered{}:
      {==}
    case FO.incomparable{}:
      {==}

def le_read(m: Maybe<&2, FO.Standing>, +x: E.CypherCmp3, h: Agree(m, x)) -> O.Right(FO.read(m, True{}, True{}, False{}), E.apply_comparison3(A.binary_le{}, x)):
  match m:
    case None{}:
      Unit{}
    case Some{+s}:
      %Equal.sym(E.CypherCmp3, x, cmp3(s), h) : O.Right(FO.read(Some{s}, True{}, True{}, False{}), E.apply_comparison3(A.binary_le{}, _))
      le_cases(s)

def le_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FO.v_le(a, b), E.apply_binary(A.binary_le{}, a, b)):
  le_read(FO.stand(a, b), E.compare3(a, b), stand_ok(a, b))

def gt_cases(s: FO.Standing) -> O.Right(FO.read(Some{s}, False{}, False{}, True{}), E.apply_comparison3(A.binary_gt{}, cmp3(s))):
  match s:
    case FO.before{}:
      {==}
    case FO.same{}:
      {==}
    case FO.after{}:
      {==}
    case FO.unordered{}:
      {==}
    case FO.incomparable{}:
      {==}

def gt_read(m: Maybe<&2, FO.Standing>, +x: E.CypherCmp3, h: Agree(m, x)) -> O.Right(FO.read(m, False{}, False{}, True{}), E.apply_comparison3(A.binary_gt{}, x)):
  match m:
    case None{}:
      Unit{}
    case Some{+s}:
      %Equal.sym(E.CypherCmp3, x, cmp3(s), h) : O.Right(FO.read(Some{s}, False{}, False{}, True{}), E.apply_comparison3(A.binary_gt{}, _))
      gt_cases(s)

def gt_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FO.v_gt(a, b), E.apply_binary(A.binary_gt{}, a, b)):
  gt_read(FO.stand(a, b), E.compare3(a, b), stand_ok(a, b))

def ge_cases(s: FO.Standing) -> O.Right(FO.read(Some{s}, False{}, True{}, True{}), E.apply_comparison3(A.binary_ge{}, cmp3(s))):
  match s:
    case FO.before{}:
      {==}
    case FO.same{}:
      {==}
    case FO.after{}:
      {==}
    case FO.unordered{}:
      {==}
    case FO.incomparable{}:
      {==}

def ge_read(m: Maybe<&2, FO.Standing>, +x: E.CypherCmp3, h: Agree(m, x)) -> O.Right(FO.read(m, False{}, True{}, True{}), E.apply_comparison3(A.binary_ge{}, x)):
  match m:
    case None{}:
      Unit{}
    case Some{+s}:
      %Equal.sym(E.CypherCmp3, x, cmp3(s), h) : O.Right(FO.read(Some{s}, False{}, True{}, True{}), E.apply_comparison3(A.binary_ge{}, _))
      ge_cases(s)

def ge_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FO.v_ge(a, b), E.apply_binary(A.binary_ge{}, a, b)):
  ge_read(FO.stand(a, b), E.compare3(a, b), stand_ok(a, b))
