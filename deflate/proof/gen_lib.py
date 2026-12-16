# Term builders shared by the generators of the fast loop's proofs.
def tr(T, a, b, c, p, q): return f"Equal.trans({T}, {a}, {b}, {c}, {p}, {q})"
def sym(T, a, b, p): return f"Equal.sym({T}, {a}, {b}, {p})"
def cong(A, B, f, a, b, p): return f"Equal.cong({A}, {B}, {f}, {a}, {b}, {p})"
def eq(a, b, T): return "{%s == %s : %s}" % (a, b, T)
# steps: term0, (proof, term1), (proof, term2)...; a proof that starts with < goes right to left
def chain(T, t0, *steps):
    p, t = steps[0]
    if p.startswith("<"): p = sym(T, t, t0, p[1:])
    if len(steps) == 1: return p
    return tr(T, t0, t, steps[-1][1], p, chain(T, t, *steps[1:]))
def fill(s, **kw):
    import re
    prev = None
    while prev != s:
        prev = s
        s = re.sub(r"@([A-Za-z_][A-Za-z_0-9]*)@", lambda m: str(kw[m[1]]), s)
    return s
LB = "List<&2, Bool>"
LU = "List<&2, U32>"
def lt(a, b): return eq(f"Nat.is_lt({a}, {b})", "True{}", "Bool")
# telescopes: ctx is a list of (name, type)
def params(ctx): return ", ".join(("" if n[0] == "!" else "+") + n.lstrip("!") + ": " + t for n, t in ctx)
def args(ctx, **kw): return ", ".join(kw.get(n.lstrip("!").replace(".", "_"), n.lstrip("!")) for n, t in ctx)
def defn(name, ctx, ret, body, doc=None):
    return (f"# {doc}\n" if doc else "") + f"def {name}({params(ctx)}) -> {ret}:\n{body}\n\n"
def call(name, ctx, **kw): return f"{name}({args(ctx, **kw)})"
# a chain with each step a typed local: lines, and the final term
def schain(T, t0, steps, ind=2, pre="st"):
    ls, t, st = [], t0, []
    for i, (p, u) in enumerate(steps):
        if p.startswith("<"): p = sym(T, u, t, p[1:])
        ls.append(" " * ind + f"+{pre}{i} : {eq(t, u, T)} = {p}")
        st.append((f"{pre}{i}", u)); t = u
    return "\n".join(ls) + "\n" + " " * ind + chain(T, t0, *st)
