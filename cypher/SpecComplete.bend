# Completeness of the matcher: every way to give the pattern's items places
# that fits (SpecItems.Fit), in a complete row the state agrees with, is a
# match hits finds (and so one match_go answers a row for, SpecHits.go_hits).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecGraph.bend as G
import ./SpecChecks.bend as K
import ./SpecBind.bend as N
import ./SpecSteps.bend as T
import ./SpecHits.bend as H
import ./SpecItems.bend as I
import ./SpecSound.bend as U

def PL() -> Data:
  List<&2, PE.CypherPatternCheck>

def VL() -> Data:
  List<&2, A.CypherValue>

def RL() -> Data:
  List<&2, A.CypherRelationshipValue>

def IL() -> Data:
  List<&2, PE.CypherMatchItem>

def HL() -> Data:
  List<&2, H.Hit>

def WL() -> Data:
  List<&2, H.Place>

def MS() -> Data:
  Maybe<&2, PE.CypherMatchState>

def ES() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherMatchState>>

# --- A match among others ------------------------------------------------------------------------------

# the places w are those of a match in hs
type Reach<-hs: List<&2, H.Hit>, -w: List<&2, H.Place>> is Data:
  reach{r2: S.Row(), mem: B.DIn(H.Hit, H.hit{w, r2}, hs)}

def put_mem(+y: H.Place, +hs: HL(), +x: H.Hit, +m: B.DIn(H.Hit, x, hs)) -> B.DIn(H.Hit, H.place_put(y, x), H.put_all(y, hs)):
  match hs m:
    case Nil{} _:
      Empty.absurd(B.DIn(H.Hit, H.place_put(y, x), Nil{}), m)
    case +h <> +rest B.inl{+e}:
      B.inl{Equal.cong(H.Hit, H.Hit, z => H.place_put(y, z), x, h, e)}
    case +h <> +rest B.inr{+i}:
      B.inr{put_mem(y, rest, x, i)}

def walk_mem(+s: S.Step, +hs: HL(), +x: H.Hit, +m: B.DIn(H.Hit, x, hs)) -> B.DIn(H.Hit, H.walk_put(s, x), H.walk_all(s, hs)):
  match hs m:
    case Nil{} _:
      Empty.absurd(B.DIn(H.Hit, H.walk_put(s, x), Nil{}), m)
    case +h <> +rest B.inl{+e}:
      B.inl{Equal.cong(H.Hit, H.Hit, z => H.walk_put(s, z), x, h, e)}
    case +h <> +rest B.inr{+i}:
      B.inr{walk_mem(s, rest, x, i)}

def reach_put(+y: H.Place, +hs: HL(), +w: WL(), +h: Reach<hs, w>) -> Reach<H.put_all(y, hs), y <> w>:
  match h:
    case reach{+r2, +m}:
      reach{r2, put_mem(y, hs, H.hit{w, r2}, m)}

def reach_walk(+s: S.Step, +hs: HL(), +w: WL(), +h: Reach<hs, w>) -> Reach<H.walk_all(s, hs), H.longer(s, w)>:
  match h:
    case reach{+r2, +m}:
      reach{r2, walk_mem(s, hs, H.hit{w, r2}, m)}

def reach_l(+a: HL(), +b: HL(), +w: WL(), +h: Reach<a, w>) -> Reach<List.append(&2, H.Hit, a, b), w>:
  match h:
    case reach{+r2, +m}:
      reach{r2, B.in_app_l(H.Hit, H.hit{w, r2}, a, b, m)}

def reach_r(+a: HL(), +b: HL(), +w: WL(), +h: Reach<b, w>) -> Reach<List.append(&2, H.Hit, a, b), w>:
  match h:
    case reach{+r2, +m}:
      reach{r2, B.in_app_r(H.Hit, H.hit{w, r2}, a, b, m)}

def reach_from(+m: MS(), +st2: PE.CypherMatchState, -after: PE.CypherMatchState -> HL(), +w: WL(), +e: {m == Some{st2} : MS()}, +h: Reach<after(st2), w>) -> Reach<H.from(m, after), w>:
  %Equal.sym(MS(), m, Some{st2}, e) : Reach<H.from(_, after), w>
  h

def state_from(+c: ES(), +st2: PE.CypherMatchState, +e: {c == R.eval_ok{Some{st2}} : ES()}) -> {H.state_of(c) == Some{st2} : MS()}:
  %Equal.sym(ES(), c, R.eval_ok{Some{st2}}, e) : {H.state_of(_) == Some{st2} : MS()}
  {==}

# --- What is known of a state ---------------------------------------------------------------------------

def AheadS(+st: PE.CypherMatchState, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match st:
    case PE.match_state{+row, +late, _, _, _, _}:
      T.Ahead(row, late, db, r, p)

def FullS(+st: PE.CypherMatchState, +items: IL(), +r: S.Row()) -> Data:
  match st:
    case PE.match_state{+row, _, _, _, _, _}:
      {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(items))) == True{} : Bool}

def FitS(+w: WL(), +items: IL(), +st: PE.CypherMatchState, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match st:
    case PE.match_state{_, _, +seen, +node, +path, +walk}:
      I.Fit(w, items, node, path, seen, walk, db, r, p)

# the steps of the walk the places begin with
def lead(+w: WL()) -> Nat:
  match w:
    case H.at_walk{+ss} <> _:
      List.length(&2, S.Step, ss)
    case _:
      0n

# the places a loop over nodes or relationships of the graph tries next
def Choice(turn: Nat, items: IL(), w: WL(), +nodes: List<&2, A.CypherNodeValue>, +rels: RL()) -> Data:
  match turn:
    case 1n+_:
      Unit
    case 0n:
      match items w:
        case PE.item_node{_} <> _ H.at_node{n} <> _:
          B.DIn(A.CypherNodeValue, n, nodes)
        case PE.item_relationship{_, _} <> _ H.at_rel{S.step{rel, _}} <> _:
          B.DIn(A.CypherRelationshipValue, rel, rels)
        case PE.item_walk{_, _} <> _ H.at_walk{S.step{rel, _} <> _} <> _:
          B.DIn(A.CypherRelationshipValue, rel, rels)
        case _ _:
          Empty
