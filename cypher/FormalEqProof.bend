# =, <> and IN: the evaluator's answers are FormalEq.bend's. (The case
# analyses between "gen" and "end" lines are tools/formal_gen.py's.)
import Base
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Temporal.bend as T
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Outcome.bend as O
import ./FormalEq.bend as FQ

# the evaluator's comparison: None{} for null
def ternary(t: FQ.Truth) -> Maybe<&2, Bool>:
  match t:
    case FQ.yes{}:
      Some{True{}}
    case FQ.no{}:
      Some{False{}}
    case FQ.unknown{}:
      None{}

# it is the semantics' one, where there is one
def Agree(m: Maybe<&2, FQ.Truth>, x: Maybe<&2, Bool>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{t}:
      {x == ternary(t) : Maybe<&2, Bool>}

def truth_ok(c: Bool) -> {Some{c} == ternary(FQ.truth(c)) : Maybe<&2, Bool>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def both3_ok(s: FQ.Truth, t: FQ.Truth) -> {E.ternary_and(ternary(s), ternary(t)) == ternary(FQ.both3(s, t)) : Maybe<&2, Bool>}:
  match s t:
    case FQ.yes{} FQ.yes{}:
      {==}
    case FQ.yes{} FQ.no{}:
      {==}
    case FQ.yes{} FQ.unknown{}:
      {==}
    case FQ.no{} FQ.yes{}:
      {==}
    case FQ.no{} FQ.no{}:
      {==}
    case FQ.no{} FQ.unknown{}:
      {==}
    case FQ.unknown{} FQ.yes{}:
      {==}
    case FQ.unknown{} FQ.no{}:
      {==}
    case FQ.unknown{} FQ.unknown{}:
      {==}

def both_ok(m: Maybe<&2, FQ.Truth>, n: Maybe<&2, FQ.Truth>, +x: Maybe<&2, Bool>, +y: Maybe<&2, Bool>, hm: Agree(m, x), hn: Agree(n, y)) -> Agree(FQ.both(m, n), E.ternary_and(x, y)):
  match m n:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{s} Some{t}:
      %Equal.sym(Maybe<&2, Bool>, x, ternary(s), hm) : {E.ternary_and(_, y) == ternary(FQ.both3(s, t)) : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, y, ternary(t), hn) : {E.ternary_and(ternary(s), _) == ternary(FQ.both3(s, t)) : Maybe<&2, Bool>}
      both3_ok(s, t)

# --- paths ------------------------------------------------------------------------

def path_both(c: Bool, m: Maybe<&2, FQ.Truth>, +r: Bool, h: Agree(m, Some{r})) -> Agree(FQ.both(Some{FQ.truth(c)}, m), Some{Bool.and(c, r)}):
  match c:
    case True{}:
      match m:
        case None{}:
          Unit{}
        case Some{t}:
          h
    case False{}:
      match m:
        case None{}:
          Unit{}
        case Some{t}:
          {==}

def step_ok(+a: A.CypherValue, +b: A.CypherValue, +xr: List<&2, A.CypherValue>, +yr: List<&2, A.CypherValue>, ih: Agree(FQ.same_path(xr, yr), Some{R.value_eq(A.cypher_path{xr}, A.cypher_path{yr})})) -> Agree(FQ.same_path(a <> xr, b <> yr), Some{R.value_eq(A.cypher_path{a <> xr}, A.cypher_path{b <> yr})}):
  # gen: step_cases
  match a:
    case A.cypher_null{}:
      Unit{}
    case A.cypher_bool{+x0}:
      Unit{}
    case A.cypher_integer{+x0}:
      Unit{}
    case A.cypher_float{+x0}:
      Unit{}
    case A.cypher_string{+x0}:
      Unit{}
    case A.cypher_bytes{+x0}:
      Unit{}
    case A.cypher_date{+x0}:
      Unit{}
    case A.cypher_time{+x0, +x1}:
      Unit{}
    case A.cypher_local_time{+x0}:
      Unit{}
    case A.cypher_local_datetime{+x0, +x1}:
      Unit{}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      Unit{}
    case A.cypher_duration{+x0}:
      Unit{}
    case A.cypher_point{+x0}:
      Unit{}
    case A.cypher_list{+x0}:
      Unit{}
    case A.cypher_map{+x0}:
      Unit{}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          Unit{}
        case A.cypher_bool{+y0}:
          Unit{}
        case A.cypher_integer{+y0}:
          Unit{}
        case A.cypher_float{+y0}:
          Unit{}
        case A.cypher_string{+y0}:
          Unit{}
        case A.cypher_bytes{+y0}:
          Unit{}
        case A.cypher_date{+y0}:
          Unit{}
        case A.cypher_time{+y0, +y1}:
          Unit{}
        case A.cypher_local_time{+y0}:
          Unit{}
        case A.cypher_local_datetime{+y0, +y1}:
          Unit{}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          Unit{}
        case A.cypher_duration{+y0}:
          Unit{}
        case A.cypher_point{+y0}:
          Unit{}
        case A.cypher_list{+y0}:
          Unit{}
        case A.cypher_map{+y0}:
          Unit{}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          path_both(String.eq(x0, y0), FQ.same_path(xr, yr), R.value_eq(A.cypher_path{xr}, A.cypher_path{yr}), ih)
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          path_both(False{}, FQ.same_path(xr, yr), R.value_eq(A.cypher_path{xr}, A.cypher_path{yr}), ih)
        case A.cypher_path{+y0}:
          Unit{}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          Unit{}
        case A.cypher_bool{+y0}:
          Unit{}
        case A.cypher_integer{+y0}:
          Unit{}
        case A.cypher_float{+y0}:
          Unit{}
        case A.cypher_string{+y0}:
          Unit{}
        case A.cypher_bytes{+y0}:
          Unit{}
        case A.cypher_date{+y0}:
          Unit{}
        case A.cypher_time{+y0, +y1}:
          Unit{}
        case A.cypher_local_time{+y0}:
          Unit{}
        case A.cypher_local_datetime{+y0, +y1}:
          Unit{}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          Unit{}
        case A.cypher_duration{+y0}:
          Unit{}
        case A.cypher_point{+y0}:
          Unit{}
        case A.cypher_list{+y0}:
          Unit{}
        case A.cypher_map{+y0}:
          Unit{}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          path_both(False{}, FQ.same_path(xr, yr), R.value_eq(A.cypher_path{xr}, A.cypher_path{yr}), ih)
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          path_both(String.eq(x0, y0), FQ.same_path(xr, yr), R.value_eq(A.cypher_path{xr}, A.cypher_path{yr}), ih)
        case A.cypher_path{+y0}:
          Unit{}
    case A.cypher_path{+x0}:
      Unit{}
  # end

def path_ok(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> Agree(FQ.same_path(xs, ys), Some{R.value_eq(A.cypher_path{xs}, A.cypher_path{ys})}):
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> _:
      {==}
    case _ <> _ Nil{}:
      {==}
    case +x <> +xr +y <> +yr:
      step_ok(x, y, xr, yr, path_ok(xr, yr))

# --- maps -------------------------------------------------------------------------

def found(t: Maybe<&2, FQ.Taken>) -> Maybe<&2, E.CypherEntryFound>:
  match t:
    case None{}:
      None{}
    case Some{FQ.taken{value, others}}:
      Some{E.entry_found{value, others}}

def keeping_ok(e: A.CypherMapEntry, t: Maybe<&2, FQ.Taken>) -> {found(FQ.keeping(e, t)) == E.entry_after(e, found(t)) : Maybe<&2, E.CypherEntryFound>}:
  match t:
    case None{}:
      {==}
    case Some{FQ.taken{value, others}}:
      {==}

def take_step(c: Bool, +k: String, +key: String, +value: A.CypherValue, +rest: List<&2, A.CypherMapEntry>, ih: {found(FQ.take(rest, k)) == E.entry_take(rest, k) : Maybe<&2, E.CypherEntryFound>}) -> {found(Bool.pick(Maybe<&2, FQ.Taken>, c, Some{FQ.taken{value, rest}}, FQ.keeping(A.cypher_map_entry{key, value}, FQ.take(rest, k)))) == E.entry_take.go(c, key, value, rest, _ => E.entry_take(rest, k)) : Maybe<&2, E.CypherEntryFound>}:
  match c:
    case True{}:
      {==}
    case False{}:
      %ih : {found(FQ.keeping(A.cypher_map_entry{key, value}, FQ.take(rest, k))) == E.entry_after(A.cypher_map_entry{key, value}, _) : Maybe<&2, E.CypherEntryFound>}
      keeping_ok(A.cypher_map_entry{key, value}, FQ.take(rest, k))

def take_ok(entries: List<&2, A.CypherMapEntry>, +k: String) -> {found(FQ.take(entries, k)) == E.entry_take(entries, k) : Maybe<&2, E.CypherEntryFound>}:
  match entries:
    case Nil{}:
      {==}
    case A.cypher_map_entry{+key, +value} <> +rest:
      take_step(String.eq(k, key), k, key, value, rest, take_ok(rest, k))

def entry_ok(
  t: Maybe<&2, FQ.Taken>,
  +w: A.CypherValue,
  +rest: List<&2, A.CypherMapEntry>,
  hv: @other: A.CypherValue -> Agree(FQ.eq3(w, other), E.ternary_eq(w, other)),
  hr: @others: List<&2, A.CypherMapEntry> -> Agree(FQ.eq3(A.cypher_map{rest}, A.cypher_map{others}), E.ternary_eq(A.cypher_map{rest}, A.cypher_map{others}))
) -> Agree(FQ.entry_eq(t, other => FQ.eq3(w, other), others => FQ.eq3(A.cypher_map{rest}, A.cypher_map{others})), E.ternary_eq.entry(found(t), other => E.ternary_eq(w, other), others => E.ternary_eq(A.cypher_map{rest}, A.cypher_map{others}))):
  match t:
    case None{}:
      {==}
    case Some{FQ.taken{+value, +others}}:
      both_ok(FQ.eq3(w, value), FQ.eq3(A.cypher_map{rest}, A.cypher_map{others}), E.ternary_eq(w, value), E.ternary_eq(A.cypher_map{rest}, A.cypher_map{others}), hv(value), hr(others))

# --- = --------------------------------------------------------------------------------

def eq3_ok(+a: A.CypherValue, +b: A.CypherValue) -> Agree(FQ.eq3(a, b), E.ternary_eq(a, b)):
  # gen: eq_cases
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(Cmp.is_eq(FL.i64_cmp_f64(x0, y0)))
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(Cmp.is_eq(FL.i64_cmp_f64(y0, x0)))
        case A.cypher_float{+y0}:
          truth_ok(FL.eq(x0, y0))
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(T.temporal_eq(A.cypher_date{x0}, A.cypher_date{y0}))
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(T.temporal_eq(A.cypher_time{x0, x1}, A.cypher_time{y0, y1}))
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(T.temporal_eq(A.cypher_local_time{x0}, A.cypher_local_time{y0}))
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(T.temporal_eq(A.cypher_local_datetime{x0, x1}, A.cypher_local_datetime{y0, y1}))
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(T.temporal_eq(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_datetime{y0, y1, y2, y3}))
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          truth_ok(T.temporal_eq(A.cypher_duration{x0}, A.cypher_duration{y0}))
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{Nil{}}:
          {==}
        case A.cypher_list{+y0 <> +y1}:
          {==}
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
          both_ok(FQ.eq3(x0, y0), FQ.eq3(A.cypher_list{x1}, A.cypher_list{y1}), E.ternary_eq(x0, y0), E.ternary_eq(A.cypher_list{x1}, A.cypher_list{y1}), eq3_ok(x0, y0), eq3_ok(A.cypher_list{x1}, A.cypher_list{y1}))
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
          {==}
    case A.cypher_map{A.cypher_map_entry{+x0, +x1} <> +x2}:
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
          {==}
        case A.cypher_map{+y0}:
          %take_ok(y0, x0) : Agree(FQ.entry_eq(FQ.take(y0, x0), other => FQ.eq3(x1, other), others => FQ.eq3(A.cypher_map{x2}, A.cypher_map{others})), E.ternary_eq.entry(_, other => E.ternary_eq(x1, other), others => E.ternary_eq(A.cypher_map{x2}, A.cypher_map{others})))
          entry_ok(FQ.take(y0, x0), x1, x2, other => eq3_ok(x1, other), others => eq3_ok(A.cypher_map{x2}, A.cypher_map{others}))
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          truth_ok(String.eq(x0, y0))
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          truth_ok(String.eq(x0, y0))
        case A.cypher_path{Nil{}}:
          {==}
        case A.cypher_path{+y0 <> +y1}:
          {==}
    case A.cypher_path{Nil{}}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          path_ok(Nil{}, Nil{})
        case A.cypher_path{+y0 <> +y1}:
          path_ok(Nil{}, y0 <> y1)
    case A.cypher_path{+x0 <> +x1}:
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
        case A.cypher_map{Nil{}}:
          {==}
        case A.cypher_map{A.cypher_map_entry{+y0, +y1} <> +y2}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{Nil{}}:
          path_ok(x0 <> x1, Nil{})
        case A.cypher_path{+y0 <> +y1}:
          path_ok(x0 <> x1, y0 <> y1)
  # end

def match_truth(t: FQ.Truth) -> {R.eval_ok{E.ternary_value(False{}, ternary(t))} == R.eval_ok{FQ.truth_value(t)} : R.CypherEval<A.CypherValue>}:
  match t:
    case FQ.yes{}:
      {==}
    case FQ.no{}:
      {==}
    case FQ.unknown{}:
      {==}

def match_not(t: FQ.Truth) -> {R.eval_ok{E.ternary_value(True{}, ternary(t))} == R.eval_ok{FQ.truth_value(FQ.not3(t))} : R.CypherEval<A.CypherValue>}:
  match t:
    case FQ.yes{}:
      {==}
    case FQ.no{}:
      {==}
    case FQ.unknown{}:
      {==}

def answer_ok(m: Maybe<&2, FQ.Truth>, +x: Maybe<&2, Bool>, h: Agree(m, x)) -> O.Right(FQ.answer(m), R.eval_ok{E.ternary_value(False{}, x)}):
  match m:
    case None{}:
      Unit{}
    case Some{t}:
      %Equal.sym(Maybe<&2, Bool>, x, ternary(t), h) : {R.eval_ok{E.ternary_value(False{}, _)} == R.eval_ok{FQ.truth_value(t)} : R.CypherEval<A.CypherValue>}
      match_truth(t)

# a = b
def eq_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FQ.v_eq(a, b), E.apply_binary(A.binary_eq{}, a, b)):
  answer_ok(FQ.eq3(a, b), E.ternary_eq(a, b), eq3_ok(a, b))

def negated_ok(m: Maybe<&2, FQ.Truth>, +x: Maybe<&2, Bool>, h: Agree(m, x)) -> O.Right(FQ.answer(FQ.negated(m)), R.eval_ok{E.ternary_value(True{}, x)}):
  match m:
    case None{}:
      Unit{}
    case Some{t}:
      %Equal.sym(Maybe<&2, Bool>, x, ternary(t), h) : {R.eval_ok{E.ternary_value(True{}, _)} == R.eval_ok{FQ.truth_value(FQ.not3(t))} : R.CypherEval<A.CypherValue>}
      match_not(t)

# a <> b
def neq_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(FQ.v_neq(a, b), E.apply_binary(A.binary_neq{}, a, b)):
  negated_ok(FQ.eq3(a, b), E.ternary_eq(a, b), eq3_ok(a, b))

# --- IN --------------------------------------------------------------------------------

# what the evaluator has seen so far: a null comparison, or only false ones
def seen(null: Bool) -> FQ.Truth:
  match null:
    case True{}:
      FQ.unknown{}
    case False{}:
      FQ.no{}

def In(m: Maybe<&2, FQ.Truth>, null: Bool, got: A.CypherValue) -> Type:
  match m:
    case None{}:
      Unit
    case Some{t}:
      {got == FQ.truth_value(FQ.either3(seen(null), t)) : A.CypherValue}

def in_step(
  s: FQ.Truth,
  m: Maybe<&2, FQ.Truth>,
  null: Bool,
  -rest: Bool -> A.CypherValue,
  ih: @n: Bool -> In(m, n, rest(n))
) -> In(FQ.either(Some{s}, m), null, Bool.pick(A.CypherValue, E.ternary_is_true(ternary(s)), A.cypher_bool{True{}}, rest(Bool.or(null, E.ternary_is_unknown(ternary(s)))))):
  match s m null:
    case _ None{} _:
      Unit{}
    case FQ.yes{} Some{FQ.yes{}} True{}:
      {==}
    case FQ.yes{} Some{FQ.no{}} True{}:
      {==}
    case FQ.yes{} Some{FQ.unknown{}} True{}:
      {==}
    case FQ.yes{} Some{FQ.yes{}} False{}:
      {==}
    case FQ.yes{} Some{FQ.no{}} False{}:
      {==}
    case FQ.yes{} Some{FQ.unknown{}} False{}:
      {==}
    case FQ.no{} Some{FQ.yes{}} True{}:
      ih(True{})
    case FQ.no{} Some{FQ.no{}} True{}:
      ih(True{})
    case FQ.no{} Some{FQ.unknown{}} True{}:
      ih(True{})
    case FQ.no{} Some{FQ.yes{}} False{}:
      ih(False{})
    case FQ.no{} Some{FQ.no{}} False{}:
      ih(False{})
    case FQ.no{} Some{FQ.unknown{}} False{}:
      ih(False{})
    case FQ.unknown{} Some{FQ.yes{}} True{}:
      ih(True{})
    case FQ.unknown{} Some{FQ.no{}} True{}:
      ih(True{})
    case FQ.unknown{} Some{FQ.unknown{}} True{}:
      ih(True{})
    case FQ.unknown{} Some{FQ.yes{}} False{}:
      ih(True{})
    case FQ.unknown{} Some{FQ.no{}} False{}:
      ih(True{})
    case FQ.unknown{} Some{FQ.unknown{}} False{}:
      ih(True{})

def in_first(
  first: Maybe<&2, FQ.Truth>,
  +x: Maybe<&2, Bool>,
  h: Agree(first, x),
  +m: Maybe<&2, FQ.Truth>,
  +null: Bool,
  +needle: A.CypherValue,
  +rest: List<&2, A.CypherValue>,
  ih: @n: Bool -> In(m, n, E.membership_go(needle, rest, n))
) -> In(FQ.either(first, m), null, Bool.pick(A.CypherValue, E.ternary_is_true(x), A.cypher_bool{True{}}, E.membership_go(needle, rest, Bool.or(null, E.ternary_is_unknown(x))))):
  match first:
    case None{}:
      Unit{}
    case Some{+s}:
      %Equal.sym(Maybe<&2, Bool>, x, ternary(s), h) : In(FQ.either(Some{s}, m), null, Bool.pick(A.CypherValue, E.ternary_is_true(_), A.cypher_bool{True{}}, E.membership_go(needle, rest, Bool.or(null, E.ternary_is_unknown(_)))))
      in_step(s, m, null, n => E.membership_go(needle, rest, n), ih)

def in_nil(null: Bool) -> In(Some{FQ.no{}}, null, Bool.pick(A.CypherValue, null, A.cypher_null{}, A.cypher_bool{False{}})):
  match null:
    case True{}:
      {==}
    case False{}:
      {==}

def in3_ok(ws: List<&2, A.CypherValue>, +needle: A.CypherValue, +null: Bool) -> In(FQ.in3(needle, ws), null, E.membership_go(needle, ws, null)):
  match ws:
    case Nil{}:
      in_nil(null)
    case +w <> +rest:
      in_first(FQ.eq3(needle, w), E.ternary_eq(needle, w), eq3_ok(needle, w), FQ.in3(needle, rest), null, needle, rest, n => in3_ok(rest, needle, n))

def in_answer(m: Maybe<&2, FQ.Truth>, +got: A.CypherValue, h: In(m, False{}, got)) -> O.Right(FQ.answer(m), R.eval_ok{got}):
  match m:
    case None{}:
      Unit{}
    case Some{t}:
      Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, v => R.eval_ok{v}, got, FQ.truth_value(t), h)

# a IN b
def in_right(+b: A.CypherValue, +a: A.CypherValue) -> O.Right(FQ.v_in(a, b), E.apply_binary(A.binary_in{}, a, b)):
  # gen: in_cases
  match b:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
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
    case A.cypher_list{+x0}:
      in_answer(FQ.in3(a, x0), E.membership_go(a, x0, False{}), in3_ok(x0, a, False{}))
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end
