#!/usr/bin/env python3
"""Writes cypher/SpecCases.bend: the case text of two facts about Spec.bend.

same_entity: a value made of the graph's nodes and relationships is equal to
any value of the row that R.value_eq says it is equal to. The test looks at both
values, so each pair of constructors is a case.

truth_true, verdict_true: what is read of a value is true where it is true only.

over_same, on_list_same: Formal.over and Formal.on_list give the same where
what they do with a list does; pattern_none: a call whose arguments hold no
pattern is no call on a pattern (Formal.pattern_in).

usage: python3 tools/spec_cases_gen.py > SpecCases.bend (in cypher/)
"""

VALUES = [("null", 0), ("bool", 1), ("integer", 1), ("float", 1), ("string", 1), ("bytes", 1), ("date", 1), ("time", 2), ("local_time", 1), ("local_datetime", 2), ("datetime", 4), ("duration", 1), ("point", 1), ("list", 1), ("map", 1), ("node", 1), ("relationship", 1), ("path", 1)]
NAMES = "qwzs"
ENTITY = ("node", "relationship", "list", "path")

def con(name, arity, mark=""):
    return "A.cypher_%s{%s}" % (name, ", ".join(mark + NAMES[i] for i in range(arity)))

# the shapes of a value R.value_eq tells apart, $ before each variable
def others(name, arity):
    if name in ("list", "path"):
        return ["A.cypher_%s{Nil{}}" % name, "A.cypher_%s{$a <> $b}" % name]
    if name == "node":
        return ["A.cypher_node{A.cypher_node_value{$a, $b, $c}}"]
    if name == "relationship":
        return ["A.cypher_relationship{A.cypher_relationship_value{$a, $b, $c, $d, $f}}"]
    return ["A.cypher_%s{%s}" % (name, ", ".join("$" + c for c in "abcd"[:arity]))]

def same_entity():
    out = ['''def same_entity(+v: A.CypherValue, +o: A.CypherValue, +db: R.CypherDatabase, +g: {S.graph_ok(db) == True{} : Bool}, +kv: G.Known(db, v), +ko: G.Known(db, o), +e: {G.is_entity(v) == True{} : Bool}, +h: {R.value_eq(o, v) == True{} : Bool}) -> {o == v : A.CypherValue}:
  match v o:''']
    def absurd(v, o, proof):
        return "      Empty.absurd({%s == %s : A.CypherValue}, B.no(%s))" % (o, v, proof)
    for n, k in VALUES:
        if n not in ENTITY:
            out.append("    case %s _:\n%s" % (con(n, k, "+"), absurd(con(n, k), "o", "e")))
    def rows(v_pat, v, name, hits):
        for n, k in VALUES:
            if n == name:
                for pat, body in hits:
                    out.append("    case %s %s:\n%s" % (v_pat, pat, body))
            else:
                for o in others(n, k):
                    out.append("    case %s %s:\n%s" % (v_pat, o.replace("$", "+"), absurd(v, o.replace("$", ""), "h")))
    for name, ty, one, lst, ids in (("node", "CypherNodeValue", "node_one", "nodes_of", "node_id"), ("relationship", "CypherRelationshipValue", "rel_one", "rels_of", "rel_id")):
        fields = ["i1", "i2", "i3"] if name == "node" else ["i1", "i2", "i3", "i4", "i5"]
        fo = ["j" + f[1] for f in fields]
        v = "A.cypher_%s_value{%s}" % (name, ", ".join(fields)); o = "A.cypher_%s_value{%s}" % (name, ", ".join(fo))
        vp = "A.cypher_%s{A.cypher_%s_value{%s}}" % (name, name, ", ".join("+" + f for f in fields))
        op = "A.cypher_%s{A.cypher_%s_value{%s}}" % (name, name, ", ".join("+" + f for f in fo))
        body = "      Equal.cong(A.%s, A.CypherValue, x => A.cypher_%s{x}, %s, %s, G.%s(%s, %s, S.%s(db), ko, kv, G.%s_distinct(db, g), B.str_eq(j1, i1, h)))" % (ty, name, o, v, one, o, v, lst, lst[:-3])
        rows(vp, "A.cypher_%s{%s}" % (name, v), name, [(op, body)])
    for name in ("list", "path"):
        c = lambda x: "A.cypher_%s{%s}" % (name, x)
        rows(c("Nil{}"), c("Nil{}"), name, [(c("Nil{}"), "      {==}"), (c("+a <> +b"), absurd(c("Nil{}"), c("a <> b"), "h"))])
        body = '''      %s_cons(a, y, b, ys,
        same_entity(y, a, db, g, B.fst(G.Known(db, y), G.Known(db, %s), kv), B.fst(G.Known(db, a), G.Known(db, %s), ko), B.and_l(G.is_entity(y), G.is_entity(%s), e), B.and_l(R.value_eq(a, y), R.value_eq(%s, %s), h)),
        same_entity(%s, %s, db, g, B.snd(G.Known(db, y), G.Known(db, %s), kv), B.snd(G.Known(db, a), G.Known(db, %s), ko), B.and_r(G.is_entity(y), G.is_entity(%s), e), B.and_r(R.value_eq(a, y), R.value_eq(%s, %s), h)))''' % (name, c("ys"), c("b"), c("ys"), c("b"), c("ys"), c("ys"), c("b"), c("ys"), c("b"), c("ys"), c("b"), c("ys"))
        rows(c("+y <> +ys"), c("y <> ys"), name, [(c("Nil{}"), absurd(c("y <> ys"), c("Nil{}"), "h")), (c("+a <> +b"), body)])
    return "\n".join(out)

EXPRS = [("literal", 1), ("variable", 1), ("parameter", 1), ("property", 2), ("label_test", 2), ("index", 2), ("slice", 4), ("unary", 2), ("binary", 3), ("function", 3), ("case", 3), ("list", 1), ("map", 1), ("list_comprehension", 4), ("pattern", 1), ("count_star", 0), ("star", 0), ("all", 0), ("quantifier", 4), ("exists", 1), ("exists_subquery", 1), ("count_subquery", 1), ("pattern_comprehension", 4), ("reduce", 5)]

def only_true(head, shape, fails, keep=()):
    """a def by cases on a value: only True{} is true (of those in keep,
    whose truth is themselves, h says it)"""
    out = [head]
    for n, k in VALUES:
        pats = ["A.cypher_bool{True{}}", "A.cypher_bool{False{}}"] if n == "bool" else [con(n, k, "+")]
        for pat in pats:
            out.append("    case %s:" % (shape % pat))
            out.append("      {==}" if "True" in pat else "      h" if n in keep else "      Empty.absurd(%s)" % (fails % {"v": pat.replace("+", "")}))
    return "\n".join(out)

def truth_true():
    return only_true("""def truth_true(o: O.Outcome, h: {O.value_of(O.on(o, F.a_truth)) == Some{A.cypher_bool{True{}}} : Maybe<&2, A.CypherValue>}) -> {O.value_of(o) == Some{A.cypher_bool{True{}}} : Maybe<&2, A.CypherValue>}:
  match o:
    case O.fails{c}:
      h
    case O.undefined{}:
      h""", "O.gives{%s}", "{Some{%(v)s} == Some{A.cypher_bool{True{}}} : Maybe<&2, A.CypherValue>}, B.none_some(A.CypherValue, A.cypher_bool{True{}}, h)", keep=("null", "bool"))

def verdict_true():
    return only_true("""def verdict_true(m: R.CypherEval<A.CypherValue>, h: {PE.check_verdict(m) == R.eval_ok{PE.verdict_true{}} : R.CypherEval<PE.CypherVerdict>}) -> {m == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}:
  match m:
    case R.eval_error{e}:
      Empty.absurd({R.eval_error{e} == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}, B.no(Equal.cong(R.CypherEval<PE.CypherVerdict>, Bool, passes, R.eval_error{e}, R.eval_ok{PE.verdict_true{}}, h)))""", "R.eval_ok{%s}", "{R.eval_ok{%(v)s} == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}, B.no(Equal.cong(R.CypherEval<PE.CypherVerdict>, Bool, passes, PE.check_verdict(R.eval_ok{%(v)s}), R.eval_ok{PE.verdict_true{}}, h))")

def verdict_never_later():
    out = ["""def verdict_never_later(m: R.CypherEval<A.CypherValue>, h: {PE.check_verdict(m) == R.eval_ok{PE.verdict_later{}} : R.CypherEval<PE.CypherVerdict>}) -> Empty:
  match m:
    case R.eval_error{e}:
      B.no(Equal.cong(R.CypherEval<PE.CypherVerdict>, Bool, later, R.eval_error{e}, R.eval_ok{PE.verdict_later{}}, h))"""]
    for n, k in VALUES:
        pats = ["A.cypher_bool{True{}}", "A.cypher_bool{False{}}"] if n == "bool" else [con(n, k, "+")]
        for pat in pats:
            out.append("    case R.eval_ok{%s}:" % pat)
            out.append("      B.no(Equal.cong(R.CypherEval<PE.CypherVerdict>, Bool, later, PE.check_verdict(R.eval_ok{%s}), R.eval_ok{PE.verdict_later{}}, h))" % pat.replace("+", ""))
    return "\n".join(out)

def map_is():
    out = ["""type MapIs<-e: A.CypherExpr> is Data:
  is_map{items: List<&2, A.CypherMapEntryExpr>, eq: {e == A.expr_map{items} : A.CypherExpr}}

# a property map that is not refused is written out
def map_is(e: A.CypherExpr, h: {PE.properties_supported(Some{e}) == True{} : Bool}) -> MapIs<e>:
  match e:"""]
    for n, k in EXPRS:
        args = ", ".join("qwzst"[i] for i in range(k)); pat = ", ".join("+" + "qwzst"[i] for i in range(k))
        out.append("    case A.expr_%s{%s}:" % (n, pat))
        out.append("      is_map{q, {==}}" if n == "map" else "      Empty.absurd(MapIs<A.expr_%s{%s}>, B.no(h))" % (n, args))
    return "\n".join(out)


OUTCOME_TAIL = """    case O.fails{c}:
      {==}
    case O.undefined{}:
      {==}"""

def over_same():
    out = ["""def over_same(o: O.Outcome, +x: String, +u: S.Row(), +v: S.Row(), -f: List<&2, S.Row()> -> O.Outcome, -g: List<&2, S.Row()> -> O.Outcome, h: @+ws: List<&2, A.CypherValue> -> {f(F.rows_of(x, ws, u)) == g(F.rows_of(x, ws, v)) : O.Outcome}) -> {F.over(o, x, u, f) == F.over(o, x, v, g) : O.Outcome}:
  match o:""" + "\n" + OUTCOME_TAIL]
    for n, k in VALUES:
        out.append("    case O.gives{%s}:" % con(n, k))
        out.append("      h(q)" if n == "list" else "      {==}")
    return "\n".join(out)

def on_list_same():
    out = ["""def on_list_same(o: O.Outcome, -f: List<&2, A.CypherValue> -> O.Outcome, -g: List<&2, A.CypherValue> -> O.Outcome, h: @+ws: List<&2, A.CypherValue> -> {f(ws) == g(ws) : O.Outcome}) -> {F.on_list(o, f) == F.on_list(o, g) : O.Outcome}:
  match o:""" + "\n" + OUTCOME_TAIL]
    for n, k in VALUES:
        out.append("    case O.gives{%s}:" % con(n, k))
        out.append("      h(q)" if n == "list" else "      {==}")
    return "\n".join(out)

def pattern_none():
    out = ["""def pattern_none(args: List<&2, A.CypherExpr>, -name: String, -d: Bool, h: {PE.maybe_has_pattern(Some{A.expr_function{name, args, d}}) == False{} : Bool}) -> {F.pattern_in(args) == None{} : Maybe<&2, A.CypherPattern>}:
  match args:
    case Nil{}:
      {==}
    case A.expr_pattern{q} <> Nil{}:
      Empty.absurd({F.pattern_in([A.expr_pattern{q}]) == None{} : Maybe<&2, A.CypherPattern>}, B.no2(h))
    case A.expr_pattern{_} <> _ <> _:
      {==}"""]
    for n, k in EXPRS:
        if n == "pattern":
            continue
        out.append("    case A.expr_%s{%s} <> _:" % (n, ", ".join("_" for i in range(k))))
        out.append("      {==}")
    return "\n".join(out)

SAYS = """def later(m: R.CypherEval<PE.CypherVerdict>) -> Bool:
  match m:
    case R.eval_ok{PE.verdict_later{}}:
      True{}
    case _:
      False{}
def says_true(m: Maybe<&2, A.CypherValue>) -> Bool:
  match m:
    case Some{A.cypher_bool{True{}}}:
      True{}
    case _:
      False{}

def passes(m: R.CypherEval<PE.CypherVerdict>) -> Bool:
  match m:
    case R.eval_ok{PE.verdict_true{}}:
      True{}
    case _:
      False{}
"""

HEAD = '''# Generated by tools/spec_cases_gen.py: the facts about Spec.bend whose proofs
# are one case for every constructor. (See the generator for what they say.)
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Outcome.bend as O
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecGraph.bend as G
'''

CONS = '''def items_of(v: A.CypherValue) -> List<&2, A.CypherValue>:
  match v:
    case A.cypher_list{xs}:
      xs
    case A.cypher_path{xs}:
      xs
    case _:
      Nil{}
''' + "".join('''
def %(n)s_cons(-a: A.CypherValue, -y: A.CypherValue, -b: List<&2, A.CypherValue>, -ys: List<&2, A.CypherValue>, h: {a == y : A.CypherValue}, t: {A.cypher_%(n)s{b} == A.cypher_%(n)s{ys} : A.CypherValue}) -> {A.cypher_%(n)s{a <> b} == A.cypher_%(n)s{y <> ys} : A.CypherValue}:
  %%h : {A.cypher_%(n)s{a <> b} == A.cypher_%(n)s{_ <> ys} : A.CypherValue}
  Equal.cong(A.CypherValue, A.CypherValue, x => A.cypher_%(n)s{a <> items_of(x)}, A.cypher_%(n)s{b}, A.cypher_%(n)s{ys}, t)
''' % {"n": n} for n in ("list", "path"))

if __name__ == "__main__":
    print(HEAD)
    print(CONS)
    print(same_entity())
    print()
    print(SAYS)
    print(truth_true())
    print()
    print(verdict_true())
    print()
    print(verdict_never_later())
    print()
    print(map_is())
    print()
    print(over_same())
    print()
    print(on_list_same())
    print()
    print(pattern_none())
