# The matcher as a plain list: hits is every match PatternEval.match_go finds,
# in its order, each with the places the pattern's items were given. Where
# match_go answers rows, they are these (go_hits); an error it meets is a
# match that is not there.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Spec.bend as S
import ./SpecBase.bend as B

# what an item of the pattern was given: Spec.bend's path, item by item
type Place is Data:
  at_node{n: A.CypherNodeValue}
  at_rel{s: S.Step}
  at_walk{steps: List<&2, S.Step>}
  at_end{}

type Hit is Data:
  hit{w: List<&2, Place>, row: S.Row()}

def Rows() -> Data:
  List<&2, S.Row()>

def ER() -> Data:
  R.CypherEval<List<&2, S.Row()>>

def MS() -> Data:
  Maybe<&2, PE.CypherMatchState>

def ES() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherMatchState>>

def place_put(+x: Place, +h: Hit) -> Hit:
  match h:
    case hit{w, r}:
      hit{x <> w, r}

def put_all(+x: Place, +hs: List<&2, Hit>) -> List<&2, Hit>:
  match hs:
    case Nil{}:
      Nil{}
    case h <> rest:
      place_put(x, h) <> put_all(x, rest)

# the walk the places begin with, one step longer at its start
def longer(+s: S.Step, +w: List<&2, Place>) -> List<&2, Place>:
  match w:
    case at_walk{steps} <> rest:
      at_walk{s <> steps} <> rest
    case _:
      w

def walk_put(+s: S.Step, +h: Hit) -> Hit:
  match h:
    case hit{w, r}:
      hit{longer(s, w), r}

def walk_all(+s: S.Step, +hs: List<&2, Hit>) -> List<&2, Hit>:
  match hs:
    case Nil{}:
      Nil{}
    case h <> rest:
      walk_put(s, h) <> walk_all(s, rest)

def state_of(+e: ES()) -> MS():
  match e:
    case R.eval_error{_}:
      None{}
    case R.eval_ok{m}:
      m

def node_of(+st: PE.CypherMatchState) -> A.CypherNodeValue:
  match st:
    case PE.match_state{_, _, _, node, _, _}:
      node

def from(+m: MS(), next: PE.CypherMatchState -> List<&2, Hit>) -> List<&2, Hit>:
  match m:
    case None{}:
      Nil{}
    case Some{st}:
      next(st)

def last_hit(+r: R.CypherEval<Maybe<&2, PE.CypherRowSoFar>>) -> List<&2, Hit>:
  match r:
    case R.eval_ok{Some{PE.row_so_far{row, _}}}:
      [hit{Nil{}, row}]
    case _:
      Nil{}

def complete_hit(+st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row()) -> List<&2, Hit>:
  match st:
    case PE.match_state{row, late, _, _, _, _}:
      last_hit(PE.checks_pass(late, True{}, row, Nil{}, db, p))

def walk_ends(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row()) -> ES():
  PE.walk_end(PE.may_end(rho, PE.walk_length(st)), rho, chi, st, db, p)

def may_go(+rho: A.CypherRelationshipPattern, +st: PE.CypherMatchState, +db: R.CypherDatabase) -> List<&2, A.CypherRelationshipValue>:
  Bool.pick(List<&2, A.CypherRelationshipValue>, PE.may_grow(rho, PE.walk_length(st)), PE.db_relationships(db), Nil{})

def HL() -> Data:
  List<&2, Hit>

# the recursion is match_go's
def hits(
  items: List<&2, PE.CypherMatchItem>,
  +hops: List<&2, A.CypherRelationshipValue>,
  +turn: Nat,
  nodes: List<&2, A.CypherNodeValue>,
  rels: List<&2, A.CypherRelationshipValue>,
  +st: PE.CypherMatchState,
  +db: R.CypherDatabase,
  +p: S.Row()
) -> List<&2, Hit>:
  match items hops turn nodes rels:
    case Nil{} _ _ _ _:
      complete_hit(st, db, p)
    case PE.item_end{name} <> +rest _ _ _ _:
      from(PE.part_end(name, st), next => put_all(at_end{}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)))

    case PE.item_node{chi} <> rest _ 1n+left _ _:
      hits(PE.item_node{chi} <> rest, hops, left, PE.db_nodes(db), Nil{}, st, db, p)
    case PE.item_node{_} <> _ _ 0n Nil{} _:
      Nil{}
    case PE.item_node{+chi} <> +rest _ 0n +n <> more _:
      List.append(&2, Hit,
        from(state_of(PE.start_at(chi, n, st, db, p)), next => put_all(at_node{n}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))),
        hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, st, db, p))

    case PE.item_relationship{rho, chi} <> rest _ 1n+left _ _:
      hits(PE.item_relationship{rho, chi} <> rest, hops, left, Nil{}, PE.db_relationships(db), st, db, p)
    case PE.item_relationship{_, _} <> _ _ 0n _ Nil{}:
      Nil{}
    case PE.item_relationship{+rho, +chi} <> +rest _ 0n _ +rel <> more:
      List.append(&2, Hit,
        from(state_of(PE.relationship_at(rho, chi, rel, st, db, p)), +next => put_all(at_rel{S.step{rel, node_of(next)}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))),
        hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, st, db, p))

    case PE.item_walk{+rho, +chi} <> +rest _ 1n+left _ _:
      List.append(&2, Hit,
        from(state_of(walk_ends(rho, chi, st, db, p)), next => put_all(at_walk{Nil{}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))),
        hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, may_go(rho, st, db), st, db, p))
    case PE.item_walk{_, _} <> _ Nil{} 0n _ _:
      Nil{}
    case PE.item_walk{_, _} <> _ _ <> _ 0n _ Nil{}:
      Nil{}
    case PE.item_walk{+rho, +chi} <> +rest +hop <> +fewer 0n _ +rel <> more:
      List.append(&2, Hit,
        from(state_of(PE.walk_on(rho, rel, st, db, p)), +next => walk_all(S.step{rel, node_of(next)}, hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))),
        hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, st, db, p))

def rows(+hs: List<&2, Hit>) -> Rows():
  match hs:
    case Nil{}:
      Nil{}
    case hit{_, r} <> rest:
      r <> rows(rest)

def places(+hs: List<&2, Hit>) -> List<&2, List<&2, Place>>:
  match hs:
    case Nil{}:
      Nil{}
    case hit{w, _} <> rest:
      w <> places(rest)

def found(+e: ER()) -> Bool:
  match e:
    case R.eval_ok{_}:
      True{}
    case R.eval_error{_}:
      False{}

def go_error(+items: List<&2, PE.CypherMatchItem>, +hops: List<&2, A.CypherRelationshipValue>, +turn: Nat, +nodes: List<&2, A.CypherNodeValue>, +rels: List<&2, A.CypherRelationshipValue>, +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +e: R.CypherRuntimeError) -> {PE.match_go(items, hops, turn, nodes, rels, st, db, p, R.eval_error{e}) == R.eval_error{e} : ER()}:
  match items hops turn nodes rels:
    case Nil{} _ _ _ _:
      {==}
    case PE.item_end{_} <> _ _ _ _ _:
      {==}
    case PE.item_node{_} <> _ _ 0n Nil{} _:
      {==}
    case PE.item_node{_} <> _ _ 0n _ <> _ _:
      {==}
    case PE.item_node{_} <> _ _ 1n+_ _ _:
      {==}
    case PE.item_relationship{_, _} <> _ _ 0n _ Nil{}:
      {==}
    case PE.item_relationship{_, _} <> _ _ 0n _ _ <> _:
      {==}
    case PE.item_relationship{_, _} <> _ _ 1n+_ _ _:
      {==}
    case PE.item_walk{_, _} <> _ _ 1n+_ _ _:
      {==}
    case PE.item_walk{_, _} <> _ Nil{} 0n _ _:
      {==}
    case PE.item_walk{_, _} <> _ _ <> _ 0n _ Nil{}:
      {==}
    case PE.item_walk{_, _} <> _ _ <> _ 0n _ _ <> _:
      {==}

# --- match_go answers the rows of hits ------------------------------------------------------------

# the rows put before acc, last first
def onto(+xs: Rows(), +acc: Rows()) -> Rows():
  List.reverse.go(&2, S.Row(), xs, acc)

def onto_app(+a: HL(), +b: HL(), +acc: Rows()) -> {onto(rows(List.append(&2, Hit, a, b)), acc) == onto(rows(b), onto(rows(a), acc)) : Rows()}:
  match a:
    case Nil{}:
      {==}
    case hit{w, r} <> rest:
      onto_app(rest, b, r <> acc)

def rows_put(+x: Place, +hs: HL()) -> {rows(put_all(x, hs)) == rows(hs) : Rows()}:
  match hs:
    case Nil{}:
      {==}
    case hit{w, r} <> rest:
      Equal.cong(Rows(), Rows(), l => r <> l, rows(put_all(x, rest)), rows(rest), rows_put(x, rest))

def rows_walk(+x: S.Step, +hs: HL()) -> {rows(walk_all(x, hs)) == rows(hs) : Rows()}:
  match hs:
    case Nil{}:
      {==}
    case hit{w, r} <> rest:
      Equal.cong(Rows(), Rows(), l => r <> l, rows(walk_all(x, rest)), rows(rest), rows_walk(x, rest))

def rows_in(+e: ER(), +d: Rows()) -> Rows():
  match e:
    case R.eval_ok{xs}:
      xs
    case _:
      d

def ok_is(+a: Rows(), +b: Rows(), +h: {R.eval_ok{a} == R.eval_ok{b} : ER()}) -> {b == a : Rows()}:
  Equal.sym(Rows(), a, b, Equal.cong(ER(), Rows(), e => rows_in(e, a), R.eval_ok{a}, R.eval_ok{b}, h))

def not_ok(+e: R.CypherRuntimeError, +b: Rows(), +h: {R.eval_error{e} == R.eval_ok{b} : ER()}) -> Empty:
  B.no(Equal.cong(ER(), Bool, x => found(x), R.eval_error{e}, R.eval_ok{b}, h))

# one choice, and what goes on from it
def choice(+c: ES(), -next: PE.CypherMatchState -> ER(), -after: PE.CypherMatchState -> HL(), +r0: Rows(), +mid: Rows(), ih: @+st: PE.CypherMatchState -> {next(st) == R.eval_ok{mid} : ER()} -> {mid == onto(rows(after(st)), r0) : Rows()}, +h: {PE.match_then(c, r0, next) == R.eval_ok{mid} : ER()}) -> {mid == onto(rows(from(state_of(c), after)), r0) : Rows()}:
  match c:
    case R.eval_error{e}:
      Empty.absurd({mid == r0 : Rows()}, not_ok(e, mid, h))
    case R.eval_ok{None{}}:
      ok_is(r0, mid, h)
    case R.eval_ok{Some{st}}:
      ih(st, h)

# a choice, then the others: rest is match_go on those, from the rows so far
def loop(+x: ER(), -rest: ER() -> ER(), +a: HL(), +b: HL(), +r0: Rows(), +out: Rows(), ha: @+mid: Rows() -> {x == R.eval_ok{mid} : ER()} -> {mid == onto(rows(a), r0) : Rows()}, hb: @+mid: Rows() -> {rest(R.eval_ok{mid}) == R.eval_ok{out} : ER()} -> {out == onto(rows(b), mid) : Rows()}, he: @+e: R.CypherRuntimeError -> {rest(R.eval_error{e}) == R.eval_error{e} : ER()}, +h: {rest(x) == R.eval_ok{out} : ER()}) -> {out == onto(rows(List.append(&2, Hit, a, b)), r0) : Rows()}:
  match x:
    case R.eval_error{e}:
      Empty.absurd({out == onto(rows(List.append(&2, Hit, a, b)), r0) : Rows()}, not_ok(e, out, Equal.trans(ER(), R.eval_error{e}, rest(R.eval_error{e}), R.eval_ok{out}, Equal.sym(ER(), rest(R.eval_error{e}), R.eval_error{e}, he(e)), h)))
    case R.eval_ok{mid}:
      %Equal.sym(Rows(), onto(rows(List.append(&2, Hit, a, b)), r0), onto(rows(b), onto(rows(a), r0)), onto_app(a, b, r0)) : {out == _ : Rows()}
      %ha(mid, {==}) : {out == onto(rows(b), _) : Rows()}
      hb(mid, h)

def put_rows(+x: Place, +hs: HL(), +r0: Rows(), +mid: Rows(), +h: {mid == onto(rows(hs), r0) : Rows()}) -> {mid == onto(rows(put_all(x, hs)), r0) : Rows()}:
  %Equal.sym(Rows(), rows(put_all(x, hs)), rows(hs), rows_put(x, hs)) : {mid == onto(_, r0) : Rows()}
  h

def walk_rows(+x: S.Step, +hs: HL(), +r0: Rows(), +mid: Rows(), +h: {mid == onto(rows(hs), r0) : Rows()}) -> {mid == onto(rows(walk_all(x, hs)), r0) : Rows()}:
  %Equal.sym(Rows(), rows(walk_all(x, hs)), rows(hs), rows_walk(x, hs)) : {mid == onto(_, r0) : Rows()}
  h

def last_rows(+c: R.CypherEval<Maybe<&2, PE.CypherRowSoFar>>, +r0: Rows(), +out: Rows(), +h: {PE.row_found(c, r0) == R.eval_ok{out} : ER()}) -> {out == onto(rows(last_hit(c)), r0) : Rows()}:
  match c:
    case R.eval_error{e}:
      Empty.absurd({out == r0 : Rows()}, not_ok(e, out, h))
    case R.eval_ok{None{}}:
      ok_is(r0, out, h)
    case R.eval_ok{Some{PE.row_so_far{row, _}}}:
      ok_is(row <> r0, out, h)

def complete_rows(+st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +r0: Rows(), +out: Rows(), +h: {PE.match_complete(st, r0, db, p) == R.eval_ok{out} : ER()}) -> {out == onto(rows(complete_hit(st, db, p)), r0) : Rows()}:
  match st:
    case PE.match_state{row, late, _, _, _, _}:
      last_rows(PE.checks_pass(late, True{}, row, Nil{}, db, p), r0, out, h)

# The rows match_go answers are those of hits, last first, before the rows it
# had.
def go_hits(+items: List<&2, PE.CypherMatchItem>, +hops: List<&2, A.CypherRelationshipValue>, +turn: Nat, +nodes: List<&2, A.CypherNodeValue>, +rels: List<&2, A.CypherRelationshipValue>, +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +r0: Rows(), +out: Rows(), +h: {PE.match_go(items, hops, turn, nodes, rels, st, db, p, R.eval_ok{r0}) == R.eval_ok{out} : ER()}) -> {out == onto(rows(hits(items, hops, turn, nodes, rels, st, db, p)), r0) : Rows()}:
  match items hops turn nodes rels:
    case Nil{} _ _ _ _:
      complete_rows(st, db, p, r0, out, h)
    case PE.item_end{name} <> rest _ _ _ _:
      choice(R.eval_ok{PE.part_end(name, st)}, +st2 => PE.match_go(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0}), +st2 => put_all(at_end{}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)), r0, out, st2 => e => put_rows(at_end{}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), r0, out, go_hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r0, out, e)), h)
    case PE.item_node{chi} <> rest _ 1n+left _ _:
      go_hits(PE.item_node{chi} <> rest, hops, left, PE.db_nodes(db), Nil{}, st, db, p, r0, out, h)
    case PE.item_node{_} <> _ _ 0n Nil{} _:
      ok_is(r0, out, h)
    case PE.item_node{chi} <> rest _ 0n n <> more _:
      loop(
        PE.match_then(PE.start_at(chi, n, st, db, p), r0, (+st2 => PE.match_go(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0}))),
        (x => PE.match_go(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, st, db, p, x)),
        from(state_of(PE.start_at(chi, n, st, db, p)), (+st2 => put_all(at_node{n}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)))),
        hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, st, db, p),
        r0,
        out,
        mid => e => choice(PE.start_at(chi, n, st, db, p), (+st2 => PE.match_go(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0})), (+st2 => put_all(at_node{n}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), r0, mid, st2 => e2 => put_rows(at_node{n}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), r0, mid, go_hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r0, mid, e2)), e),
        mid => e => go_hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, st, db, p, mid, out, e),
        e => go_error(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, st, db, p, e),
        h)
    case PE.item_relationship{rho, chi} <> rest _ 1n+left _ _:
      go_hits(PE.item_relationship{rho, chi} <> rest, hops, left, Nil{}, PE.db_relationships(db), st, db, p, r0, out, h)
    case PE.item_relationship{_, _} <> _ _ 0n _ Nil{}:
      ok_is(r0, out, h)
    case PE.item_relationship{rho, chi} <> rest _ 0n _ rel <> more:
      loop(
        PE.match_then(PE.relationship_at(rho, chi, rel, st, db, p), r0, (+st2 => PE.match_go(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0}))),
        (x => PE.match_go(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, st, db, p, x)),
        from(state_of(PE.relationship_at(rho, chi, rel, st, db, p)), (+st2 => put_all(at_rel{S.step{rel, node_of(st2)}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)))),
        hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, st, db, p),
        r0,
        out,
        mid => e => choice(PE.relationship_at(rho, chi, rel, st, db, p), (+st2 => PE.match_go(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0})), (+st2 => put_all(at_rel{S.step{rel, node_of(st2)}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), r0, mid, st2 => e2 => put_rows(at_rel{S.step{rel, node_of(st2)}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), r0, mid, go_hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r0, mid, e2)), e),
        mid => e => go_hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, st, db, p, mid, out, e),
        e => go_error(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, st, db, p, e),
        h)
    case PE.item_walk{rho, chi} <> rest _ 1n+left _ _:
      loop(
        PE.match_then(walk_ends(rho, chi, st, db, p), r0, (+st2 => PE.match_go(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0}))),
        (x => PE.match_go(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, may_go(rho, st, db), st, db, p, x)),
        from(state_of(walk_ends(rho, chi, st, db, p)), (+st2 => put_all(at_walk{Nil{}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)))),
        hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, may_go(rho, st, db), st, db, p),
        r0,
        out,
        mid => e => choice(walk_ends(rho, chi, st, db, p), (+st2 => PE.match_go(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0})), (+st2 => put_all(at_walk{Nil{}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), r0, mid, st2 => e2 => put_rows(at_walk{Nil{}}, hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), r0, mid, go_hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r0, mid, e2)), e),
        mid => e => go_hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, may_go(rho, st, db), st, db, p, mid, out, e),
        e => go_error(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, may_go(rho, st, db), st, db, p, e),
        h)
    case PE.item_walk{_, _} <> _ Nil{} 0n _ _:
      ok_is(r0, out, h)
    case PE.item_walk{_, _} <> _ _ <> _ 0n _ Nil{}:
      ok_is(r0, out, h)
    case PE.item_walk{rho, chi} <> rest hop <> fewer 0n _ rel <> more:
      loop(
        PE.match_then(PE.walk_on(rho, rel, st, db, p), r0, (+st2 => PE.match_go(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0}))),
        (x => PE.match_go(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, st, db, p, x)),
        from(state_of(PE.walk_on(rho, rel, st, db, p)), (+st2 => walk_all(S.step{rel, node_of(st2)}, hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p)))),
        hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, st, db, p),
        r0,
        out,
        mid => e => choice(PE.walk_on(rho, rel, st, db, p), (+st2 => PE.match_go(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p, R.eval_ok{r0})), (+st2 => walk_all(S.step{rel, node_of(st2)}, hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p))), r0, mid, st2 => e2 => walk_rows(S.step{rel, node_of(st2)}, hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), r0, mid, go_hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p, r0, mid, e2)), e),
        mid => e => go_hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, st, db, p, mid, out, e),
        e => go_error(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, st, db, p, e),
        h)

def hit_w(x: Hit) -> List<&2, Place>:
  match x:
    case hit{w, _}:
      w

def hit_r(x: Hit) -> S.Row():
  match x:
    case hit{_, r}:
      r
