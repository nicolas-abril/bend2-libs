# Spec.bend on the examples of Francis et al. (section 4, Figure 3: teachers
# and students), and on a few more cases: derivations of what matches, and
# refutations of what does not. They check the specification itself, without
# the matcher.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./Formal.bend as F

def node(id: String, label: String) -> A.CypherNodeValue:
  A.cypher_node_value{id, [label], Nil{}}

def n1() -> A.CypherNodeValue:
  node("n1", "Teacher")

def n2() -> A.CypherNodeValue:
  node("n2", "Student")

def n3() -> A.CypherNodeValue:
  node("n3", "Teacher")

def n4() -> A.CypherNodeValue:
  node("n4", "Teacher")

def rel(id: String, from: String, to: String) -> A.CypherRelationshipValue:
  A.cypher_relationship_value{id, "KNOWS", from, to, Nil{}}

def r1() -> A.CypherRelationshipValue:
  rel("r1", "n1", "n2")

def r2() -> A.CypherRelationshipValue:
  rel("r2", "n2", "n3")

def r3() -> A.CypherRelationshipValue:
  rel("r3", "n3", "n4")

# Figure 3
def g() -> R.CypherDatabase:
  R.cypher_database{[n1(), n2(), n3(), n4()], [r1(), r2(), r3()]}

def bind(a: String, n: A.CypherNodeValue) -> R.CypherBinding:
  R.cypher_binding{a, A.cypher_node{n}}

def teacher(a: String) -> A.CypherNodePattern:
  A.cypher_node_pattern{Some{a}, ["Teacher"], None{}, None{}}

def named(a: String) -> A.CypherNodePattern:
  A.cypher_node_pattern{Some{a}, Nil{}, None{}, None{}}

def anon() -> A.CypherNodePattern:
  A.cypher_node_pattern{None{}, Nil{}, None{}, None{}}

def knows(lo: Maybe<&2, U32>, hi: Maybe<&2, U32>) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{A.direction_right{}, None{}, ["KNOWS"], A.range_bounds{lo, hi}, None{}, None{}}

# --- Example 2: (n1, G, u) |= (x:Teacher) where u(x) = n1; never (n2, G, u) ------------------------------------

def example2() -> S.NodeFits(teacher("x"), n1(), g(), [bind("x", n1())], Nil{}):
  (Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{}))))

def example2_not.disc(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

# --- Example 3: n1 r1 n2 r2 n3 |= (x:Teacher)-[:KNOWS*2]->(y), u = {x: n1, y: n3} ---------------------------------

def example2_not.no(l: {False{} == True{} : Bool}) -> Empty:
  %l : example2_not.disc(_)
  Unit{}

def example2_not(h: S.NodeFits(teacher("x"), n2(), g(), [bind("x", n2())], Nil{})) -> Empty:
  match h:
    case Tuple{_, Tuple{_, Tuple{l, _}}}:
      example2_not.no(l)

def chain3() -> A.CypherPatternChain:
  A.cypher_pattern_chain{teacher("x"), [A.cypher_relationship_segment{A.cypher_relationship_pattern{A.direction_right{}, None{}, ["KNOWS"], A.range_exact{2}, None{}, None{}}, named("y")}]}

def path3() -> S.Path:
  S.path{n1(), [[S.step{r1(), n2()}, S.step{r2(), n3()}]]}

def row3() -> S.Row():
  [bind("x", n1()), bind("y", n3())]

def example3() -> S.ChainFits(chain3(), path3(), g(), row3(), Nil{}):
  (
    (Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{})))),
    (
      (
        ({==}, Unit{}),
        (
          (Inl{{==}}, (Inr{Inl{{==}}}, ({==}, ({==}, (Unit{}, Unit{}))))),
          ((Inr{Inl{{==}}}, (Inr{Inr{Inl{{==}}}}, ({==}, ({==}, (Unit{}, Unit{}))))), Unit{})
        )
      ),
      ((Inr{Inr{Inl{{==}}}}, ({==}, ({==}, (Unit{}, Unit{})))), Unit{})
    )
  )

# --- Example 5: (x:Teacher)-[:KNOWS*1..2]->()-[:KNOWS*1..2]->(y:Teacher) on n1 r1 n2 r2 n3 r3 n4 ---------------
# The same path divided in two ways: two matches, so two copies of the row.

def pattern5() -> List<&2, A.CypherPatternPart>:
  [A.pattern_part_anonymous{A.cypher_pattern_chain{teacher("x"), [A.cypher_relationship_segment{knows(Some{1}, Some{2}), anon()}, A.cypher_relationship_segment{knows(Some{1}, Some{2}), teacher("y")}]}}]

def row5() -> S.Row():
  [bind("x", n1()), bind("y", n4())]

# pi3: two steps, then one
def ws5a() -> List<&2, S.Path>:
  [S.path{n1(), [[S.step{r1(), n2()}, S.step{r2(), n3()}], [S.step{r3(), n4()}]]}]

# pi2: one step, then two
def ws5b() -> List<&2, S.Path>:
  [S.path{n1(), [[S.step{r1(), n2()}], [S.step{r2(), n3()}, S.step{r3(), n4()}]]}]

def example5a() -> S.Fits(pattern5(), g(), Nil{}, Nil{}, ws5a(), row5()):
  (
    (Unit{}, {==}),
    (
      (
        (
          (Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{})))),
          (
            (({==}, ({==}, Unit{})), ((Inl{{==}}, (Inr{Inl{{==}}}, ({==}, ({==}, (Unit{}, Unit{}))))), ((Inr{Inl{{==}}}, (Inr{Inr{Inl{{==}}}}, ({==}, ({==}, (Unit{}, Unit{}))))), Unit{}))),
            (
              (Inr{Inr{Inl{{==}}}}, (Unit{}, ({==}, (Unit{}, Unit{})))),
              (
                (({==}, ({==}, Unit{})), ((Inr{Inr{Inl{{==}}}}, (Inr{Inr{Inr{Inl{{==}}}}}, ({==}, ({==}, (Unit{}, Unit{}))))), Unit{})),
                ((Inr{Inr{Inr{Inl{{==}}}}}, ({==}, ({==}, (Unit{}, Unit{})))), Unit{})
              )
            )
          )
        )
      ),
      Unit{}
    ),
    {==}
  )

def example5b() -> S.Fits(pattern5(), g(), Nil{}, Nil{}, ws5b(), row5()):
  (
    (Unit{}, {==}),
    (
      (
        (
          (Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{})))),
          (
            (({==}, ({==}, Unit{})), ((Inl{{==}}, (Inr{Inl{{==}}}, ({==}, ({==}, (Unit{}, Unit{}))))), Unit{})),
            (
              (Inr{Inl{{==}}}, (Unit{}, ({==}, (Unit{}, Unit{})))),
              (
                (({==}, ({==}, Unit{})), ((Inr{Inl{{==}}}, (Inr{Inr{Inl{{==}}}}, ({==}, ({==}, (Unit{}, Unit{}))))), ((Inr{Inr{Inl{{==}}}}, (Inr{Inr{Inr{Inl{{==}}}}}, ({==}, ({==}, (Unit{}, Unit{}))))), Unit{}))),
                ((Inr{Inr{Inr{Inl{{==}}}}}, ({==}, ({==}, (Unit{}, Unit{})))), Unit{})
              )
            )
          )
        )
      ),
      Unit{}
    ),
    {==}
  )

# --- *0..: a walk of no relationship, from a node to itself -----------------------------------------------------------

def pattern0() -> List<&2, A.CypherPatternPart>:
  [A.pattern_part_anonymous{A.cypher_pattern_chain{named("a"), [A.cypher_relationship_segment{knows(Some{0}, None{}), named("b")}]}}]

def example_star0() -> S.Fits(pattern0(), g(), Nil{}, Nil{}, [S.path{n1(), [Nil{}]}], [bind("a", n1()), bind("b", n1())]):
  (
    (Unit{}, {==}),
    (
      (
        (Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{})))),
        ((({==}, ({==}, Unit{})), Unit{}), ((Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{})))), Unit{}))
      ),
      Unit{}
    ),
    {==}
  )

# --- An undirected relationship from a node to itself, named, in a named path ---------------------------------------

def loop() -> A.CypherRelationshipValue:
  A.cypher_relationship_value{"l", "KNOWS", "n1", "n1", Nil{}}

def g_loop() -> R.CypherDatabase:
  R.cypher_database{[n1()], [loop()]}

def pattern_loop() -> List<&2, A.CypherPatternPart>:
  [A.pattern_part_named{"p", A.cypher_pattern_chain{named("a"), [A.cypher_relationship_segment{A.cypher_relationship_pattern{A.direction_none{}, Some{"r"}, Nil{}, A.range_none{}, None{}, None{}}, named("b")}]}}]

def row_loop() -> S.Row():
  [bind("a", n1()), R.cypher_binding{"r", A.cypher_relationship{loop()}}, bind("b", n1()), R.cypher_binding{"p", A.cypher_path{[A.cypher_node{n1()}, A.cypher_relationship{loop()}, A.cypher_node{n1()}]}}]

def example_loop() -> S.Fits(pattern_loop(), g_loop(), Nil{}, Nil{}, [S.path{n1(), [[S.step{loop(), n1()}]]}], row_loop()):
  (
    (Unit{}, {==}),
    (
      (
        (
          (Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{})))),
          (({==}, ((Inl{{==}}, (Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{}))))), Unit{})), ((Inl{{==}}, ({==}, ({==}, (Unit{}, Unit{})))), Unit{}))
        ),
        {==}
      ),
      Unit{}
    ),
    {==}
  )

# --- A variable already bound: with u = {x: n3}, no match begins at n1 ----------------------------------------------

def says_n3(m: Maybe<&2, A.CypherValue>) -> Bool:
  match m:
    case Some{A.cypher_node{A.cypher_node_value{id, _, _}}}:
      String.eq(id, "n3")
    case _:
      False{}

def example_bound_not(+steps: List<&2, List<&2, S.Step>>, +r: S.Row(), h: S.Fits([A.pattern_part_anonymous{A.cypher_pattern_chain{named("x"), Nil{}}}], g(), Nil{}, [bind("x", n3())], [S.path{n1(), steps}], r)) -> Empty:
  match h:
    case Tuple{Tuple{Tuple{e1, _}, _}, Tuple{Tuple{Tuple{Tuple{_, Tuple{e2, _}}, _}, _}, _}}:
      example2_not.no(Equal.cong(Maybe<&2, A.CypherValue>, Bool, says_n3, Some{A.cypher_node{n1()}}, Some{A.cypher_node{n3()}}, Equal.sym(Maybe<&2, A.CypherValue>, Some{A.cypher_node{n3()}}, Some{A.cypher_node{n1()}}, Equal.trans(Maybe<&2, A.CypherValue>, Some{A.cypher_node{n3()}}, F.record_get("x", r), Some{A.cypher_node{n1()}}, e1, e2))))
