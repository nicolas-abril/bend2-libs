# Shared by gen_lchk.py, gen_lcut.py, gen_lmove.py and gen_lview.py: equality
# chains, the defs put in the order Bend needs, and the fields of gs4's facts.
import re

T = "True{} : Bool"
F = "False{} : Bool"
BL = "List<&2, Bool>"
LU = "List<&2, U32>"
OUT = []


def w(s):
    OUT.append(s.strip("\n") + "\n")


def chain(ty, terms, proofs):
    """terms[0] == terms[1] == ... by proofs"""
    if len(proofs) == 1:
        return proofs[0]
    return f"Equal.trans({ty}, {terms[0]}, {terms[1]}, {terms[-1]}, {proofs[0]},\n    {chain(ty, terms[1:], proofs[1:])})"


def cong(ta, tb, fn, a, b, p):
    return f"Equal.cong({ta}, {tb}, {fn}, {a}, {b}, {p})"


def sym(ty, a, b, p):
    return f"Equal.sym({ty}, {a}, {b}, {p})"


def ordered(text):
    """the defs in the order they need each other (Bend has no forward use)"""
    rest, cur, top = [], [], True
    for l in text.splitlines():
        if top is False and l[:1] not in (" ", ""):
            rest.append("\n".join(cur) + "\n")
            cur, top = [], True
        if l.startswith("def "):
            top = False
        cur.append(l)
    rest.append("\n".join(cur) + "\n")
    names = [re.search(r"(?m)^def ([\w.]+)", b).group(1) for b in rest]
    uses = [[k for k, n in enumerate(names) if k != i and re.search(r"(?<![\w.])" + re.escape(n) + r"\(", b)] for i, b in enumerate(rest)]
    done, out = set(), []

    def go(i):
        if i in done:
            return
        done.add(i)
        for k in uses[i]:
            go(k)
        out.append(rest[i])

    for i in range(len(rest)):  # the first (and the imports) has no uses
        go(i)
    return "".join(out)


def write(path, post=None):
    """post: a pass over the text (mbparam's, for the member's floor)"""
    text = ordered("\n".join(OUT))
    open(path, "w").write(post(text, path) if post else text)


def floor(text, path):
    """mbparam's pass: the defs that need the member's floor take +mfl"""
    import os
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../deflate/proof"))
    import mbparam
    return mbparam.generic(mbparam.prog(text, path), path)


GS4 = "../../../gzip-frame/proof/gs4.bend"


def sigma(name):
    """the fields of a Sigma-bodied def of gs4: [(binder or None, type)]"""
    body = re.search(r"(?m)^def " + name + r"\(.*\n((?:  .*\n)+)", open(GS4).read()).group(1)
    s = " ".join(body.split())
    out = []
    while s.startswith("Sigma<&2, &2, "):
        s = s[len("Sigma<&2, &2, "):]
        d = 0
        i = 0
        while True:
            c = s[i]
            if c in "([{<" and not s[i:i + 2] == "<&" or s[i:i + 2] == "<&":
                d += 1
            elif c in ")]}" or (c == ">" and s[i - 1] != "="):
                d -= 1
            elif c == "," and d == 0:
                break
            i += 1
        ty = s[:i]
        m = re.match(r", (\w+) => ", s[i:])
        out.append((None if m.group(1) == "_" else m.group(1), ty))
        s = s[i + m.end():]
    out.append((None, s.rstrip(">") if s.startswith("{") else s))
    return out
